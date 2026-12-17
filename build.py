"""Typeset paper.txt using the classic STIX fonts shipped with Matplotlib."""
import html
import os
from pathlib import Path
import re
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor

root = Path(__file__).parent
if os.getenv("STIX_DIR"):
    fonts = Path(os.environ["STIX_DIR"])
else:
    from matplotlib import get_data_path
    fonts = Path(get_data_path()) / "fonts" / "ttf"
for name, suff in [("Text",""), ("Heavy","Bol"), ("Slant","Italic")]:
    pdfmetrics.registerFont(TTFont(name,str(fonts/f"STIXGeneral{suff}.ttf")))
pdfmetrics.registerFontFamily("Text",normal="Text",bold="Heavy",italic="Slant")
ink,teal,gray = "#142238","#006962","#476174"
title = "How many rollouts can a standardized binary update spare?"
os.environ["SOURCE_DATE_EPOCH"] = "1797519600"
out = Canvas(str(root/"paper.pdf"),pagesize=(595,842),invariant=1)
out.setTitle(title)
out.setAuthor("")
out.setCreator("ReportLab")
out.setSubject("Random group sizes and work-normalized variance under exact mean constraints")
pages = (root/"paper.txt").read_text(encoding="utf8").strip().split("\n---\n")
spec = {"#":("Heavy",21,24,ink,11), "##":("Heavy",13.1,16,teal,4),
        "@":("Text",11.9,16,ink,7), "*":("Slant",12.4,16,teal,9),
        "=":("Text",10.1,12.5,ink,6), "":("Text",11.55,14.7,ink,7),
        "+":("Heavy",25.5,28,ink,11)}
for number,page in enumerate(pages,1):
    lines = page.splitlines()
    topic = lines.pop(0)
    out.setFillColor(HexColor(teal))
    out.setFont("Heavy",9)
    out.drawString(56,799,"STATISTICAL LEARNING    /    GROUP SAMPLING")
    out.drawRightString(539,799,topic.upper())
    out.setStrokeColor(HexColor("#ADC6C8"))
    out.line(56,789,539,789)
    out.line(56,54,539,54)
    out.setFillColor(HexColor(gray))
    out.setFont("Text",9.2)
    out.drawString(56,36,"Random group sizes for binary rewards     /     Research manuscript     ·     December 2026")
    out.drawRightString(539,36,f"{number:02d}    /    {len(pages):02d}")
    y = 768
    for line in lines:
        if not line:
            continue
        if line.startswith("| "):
            head = line.startswith("| Group")
            out.setFillColor(HexColor(teal if head else "#EFF4F4"))
            out.rect(56,y-21,483,21,fill=1,stroke=0)
            out.setFont("Heavy" if head else "Text",11)
            out.setFillColor(HexColor("#FFFFFF" if head else ink))
            for x,cell in zip([104,210,331,468],line[2:].split(" / ")):
                out.drawCentredString(x,y-14,cell)
            y -= 21 if head or line.startswith("| 8 ") else 30
            continue
        tag = line.partition(" ")[0]
        if tag not in spec:
            tag = ""
        else:
            line = line[len(tag)+1:]
        font,size,leading,color,pad = spec[tag]
        if tag=="##":
            y -= 3
        if number not in (3,14,16,17,20,22) and tag in ("","=","@"):
            size += 0.5
            leading += 1.05
        missing = set(line)-set(chr(x) for x in pdfmetrics.getFont(font).face.charWidths)
        if missing:
            print("missing",number,missing)
        text = html.escape(line)
        for sig,attr in [("_","sub"),("^","super")]:
            text = re.sub(re.escape(sig)+r"\{([^}]+)\}",r"<"+attr+r">\1</"+attr+">",text)
        text = re.sub(r"\[\[(.+?)\]\]",r"<b>\1</b>",text)
        sty = ParagraphStyle("p",fontName=font,fontSize=size,leading=leading,
            textColor=HexColor(color), alignment=1 if tag=="@" else 0, splitLongWords=0, spaceShrinkage=0)
        par = Paragraph(text,sty)
        _,height = par.wrap(483,900)
        if any(x[0]<-0.05 for x in par.blPara.lines if isinstance(x,tuple)):
            print("overflow",number,line[:60])
        if tag=="@" and height > leading + .1:
            print("wrapped",number,line)
        par.drawOn(out,56,y-height)
        y -= height+pad
    print(number,"free height",round(y-58))
    out.showPage()
out.save()

