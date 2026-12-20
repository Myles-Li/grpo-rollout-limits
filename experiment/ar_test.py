"""CPU regression checks for scoring and sampled-prefix training. No saved weights."""
from unittest.mock import patch
import torch

import ar_train as ar
from analyze import require
from protocol import sizes


def test_scoring():
    # The correct pair (1, 2) has mass .3 * .75 = .225. A greedy
    # prefix would incorrectly assign it .3 * .05 = .015.
    first = torch.tensor([.6, .3] + [.1/8]*8, dtype=torch.float64)
    second = torch.full((10, 10), .1, dtype=torch.float64)
    second[0] = torch.tensor([.55, .05, .05] + [.35/7]*7, dtype=torch.float64)
    second[1] = torch.tensor([.25/9, .25/9, .75] + [.25/9]*7, dtype=torch.float64)

    class Fixed:
        def hidden(self, x):
            return x

        def first(self, h):
            return first.log().expand(len(h), -1)

        def second(self, h, a):
            return second[a].log()

    result = ar.evaluate(Fixed(), torch.zeros(2, 1), torch.tensor([[1, 2], [0, 0]]),
                         torch.tensor([False, True]))
    require(abs(result["prob"] - (.225+.33)/2) < 1e-12, "joint probability")
    require(abs(result["no_reverse"] - .225) < 1e-12, "conditioning on the wrong digit")
    require(result["greedy"] == .5, "greedy path")
    print("true-prefix probability and greedy counterexample passed")


def test_training():
    data, _ = ar.dataset("ar", "cpu")
    original_sample, original_second = ar.sample, ar.Policy.second
    actions, received = [], []

    def capture(logp, generator):
        result = original_sample(logp, generator)
        actions.append(result.clone())
        return result

    def inspect(model, hidden, tens):
        if tens.shape == (3416,):
            received.append(tens.clone())
        return original_second(model, hidden, tens)

    # Observe real calls without altering either sampled digit.
    with patch.object(ar, "sample", capture), patch.object(ar.Policy, "second", inspect):
        ar.run(data, 4, .008, 507, "repair")
    require(len(actions) == 8 and len(received) == 4, "unexpected call counts")
    for a, b in zip(actions[::2], received, strict=True):
        require(torch.equal(a, b), "second token did not use sampled tens")
    groups = torch.split(received[0], sizes("repair"))
    require(any(g.unique().numel() > 1 for g in groups), "no within-group prefix variation")
    print("sampled tens used for all 13664 second-token draws")


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    test_scoring()
    test_training()
