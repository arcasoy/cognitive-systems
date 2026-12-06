"""Draw the two ideal lifts from the manuscript's Lean-checked comparison.

Run with Python and ReportLab. Coordinates are schematic, in printer's points.
"""
from pathlib import Path

from reportlab import rl_config
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

root = Path(__file__).resolve().parents[1]
paper = root / "papers/cognitive-systems"
# Use the same input values that the equation concordance checks against
# GoverningLaws.paired_rates and Manuscript.liftTransfer.
rows = (paper / "proof-notes.tex").read_text().splitlines()


def inputs(label):
    row = next(line for line in rows if line.startswith(label + " &"))
    return tuple(int(cell.strip()) for cell in row.split("&")[2:4])


travel = inputs("Rope travel (m)")
force = inputs("Force (N)")
work = inputs("Work (J)")
assert travel[1] == 2 * travel[0] and force[0] == 2 * force[1]
assert tuple(f * d for f, d in zip(force, travel)) == work
assert work[0] == work[1]

# Store the drawing as a compressed binary PDF stream.
rl_config.useA85 = False
c = Canvas(str(paper / "lift.pdf"), pagesize=(472, 221), invariant=1, pageCompression=1)
c.setTitle("Two ways to lift the same load")
c.setAuthor("Alexander Arcasoy")
ink, muted, pale = "#203346", "#506172", "#C3CDD2"
rope, rise = "#A64B12", "#126383"


def line(x, y, u, v, color=ink, width=1):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x, y, u, v)


def shape(fill, edge=ink, width=1):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(edge))
    c.setLineWidth(width)


def label(x, y, s, color=ink, bold=False, size=10, center=False):
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    c.setFillColor(HexColor(color))
    (c.drawCentredString if center else c.drawString)(x, y, s)


def upward(x, bottom, top, color):
    line(x, bottom, x, top - 4, color, 1.5)
    p = c.beginPath()
    p.moveTo(x, top)
    p.lineTo(x - 3.4, top - 8)
    p.lineTo(x + 3.4, top - 8)
    p.close()
    c.setFillColor(HexColor(color))
    c.drawPath(p, stroke=0, fill=1)


def wheel(x, y, radius):
    shape("#E3EAF0")
    c.circle(x, y, radius, fill=1)
    shape("#FFFFFF", muted)
    c.circle(x, y, radius - 4, fill=1)
    shape(ink)
    c.circle(x, y, 2, fill=1)


def lift(i):
    c.saveState()
    c.translate(242 * i, 0)
    label(115, 208, ("Direct lift", "Lift with a moving pulley")[i],
          bold=True, size=12, center=True)
    # The drum is seen end-on. The rope leaves its right edge vertically.
    x, drum_y, drum_r = 108, 166, 15
    free = x + i * 16
    drum = free - drum_r
    shape("#EDF1F4")
    c.roundRect(drum - 23, drum_y - 20, 46, 40, 5, fill=1)
    wheel(drum, drum_y, drum_r)
    label(drum + 32, 181, "Motor")
    line(drum + 23, 182, drum + 29, 182, muted, .75)
    label(drum + 32, 163, "Drum")
    line(drum + 6, drum_y, drum + 29, drum_y, muted, .75)
    # The shelf and the baseline locate the bottom of the crate.
    line(8, 67, 41, 67, ink, 2.4)
    line(8, 67, 8, 48, ink, 1.4)
    line(8, 51, 31, 67, ink, 1)
    label(9, 74, "Shelf", muted)
    c.setDash(2, 2)
    line(42, 67, 77, 67, pale)
    line(57, 10, 79, 10, pale)
    c.setDash()
    upward(63, 10, 67, rise)
    label(11, 32, f"Rise {travel[0]} m", rise, True)
    shape("#E8F2F5", rise, 1.25)
    c.rect(79, 10, 58, 31, fill=1)
    label(x, 22, f"{force[0]} N", rise, True, 11, True)
    if i:
        # One end is fixed. Both vertical lengths shorten as the pulley rises.
        fixed, y, r = x - 16, 70, 16
        line(fixed - 9, 146, fixed + 9, 146, ink, 2.3)
        label(24, 143, "Fixed end", muted)
        line(70, 146, 81, 146, muted, .75)
        wheel(x, y, r)
        line(x, y, x, 41, ink, 2)
        line(fixed, 146, fixed, y, rope, 2.6)
        c.setStrokeColor(HexColor(rope))
        c.setLineWidth(2.6)
        c.arc(x-r, y-r, x+r, y+r, 180, 180)
        label(151, 66, "Pulley", muted)
        line(127, 69, 147, 69, muted, .75)
        end = y
    else:
        end = 41
    line(free, drum_y, free, end, rope, 2.6)
    upward(free + 10, 96, 136, rope)
    label(free + 19, 119, f"{force[i]} N pull", rope, True)
    label(free + 19, 104, f"Reel in {travel[i]} m", rope)
    c.restoreState()


line(236, 6, 236, 219, pale, .6)
lift(0)
lift(1)
c.showPage()
c.save()
