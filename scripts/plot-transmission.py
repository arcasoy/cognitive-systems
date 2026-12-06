"""Ideal motor family in Section 4. See GoverningLaws.motor_curve,
lift_operating_points, transmission_crossing and lift_crossing_values."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

root = Path(__file__).resolve().parents[1]
plt.rcParams.update({"font.size": 8.5, "pdf.fonttype": 42, "font.family": "DejaVu Sans"})
ink, blue, orange = "#253646", "#106380", "#A44814"
fig, (shaft, drum) = plt.subplots(1, 2, figsize=(6.55, 2.35), sharey=True)
fig.subplots_adjust(left=.093, right=.97, bottom=.23, top=.87, wspace=.18)
for ax in (shaft, drum):
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines[["left", "bottom"]].set_color("#a6afb5")
    ax.tick_params(length=0, pad=4, colors=ink)
    ax.grid(axis="y", color="#e3e8eb", linewidth=.6)
    ax.set_axisbelow(True)
    ax.set(ylim=(0, 227), yticks=[0, 50, 100, 150, 200])

def label(ax, x, y, s, color=ink, ha="center"):
    ax.text(x, y, s, ha=ha, va="center", color=color,
            bbox=dict(fc="white", ec="none", pad=.4))

def point(ax, x, y, color):
    ax.plot(x, y, "s" if color == orange else "o", ms=6, color=color, mec="white", mew=.9, zorder=4)

load, free, reduction = 100, 4, 4
tie = load * (1 + 1 / reduction)

def delivered(stall, ratio):
    # At or below stall there is no steady upward lift.
    speed = free * (1 - load / (ratio * stall)) / ratio
    return np.where(speed > 0, load * speed, np.nan)

shaft.set_title("Power available at the shaft", fontsize=10, loc="left", color=ink)
shaft.set(xlim=(0, 4), xticks=range(5), xlabel="Motor speed (rad/s)", ylabel="Power (W)")
speed = np.linspace(0, free, 401)
for stall, style in [(200, "-"), (50, "-")]:
    shaft.plot(speed, stall * (1 - speed / free) * speed, style, lw=1.9, color=ink)
# Required shaft power is motor torque (load / ratio) times shaft speed.
for ratio, end, color, style in [(1, 2, blue, "--"), (reduction, free, orange, ":")]:
    shaft.plot([0, end], [0, load * end / ratio], style, color=color, lw=1.45)
label(shaft, 2.34, 132, "200 W motor")
label(shaft, 2, 30, "50 W motor")
for name, ratio, speed_at_label, position, color in [
    ("Direct drive", 1, 1.10, (1.68, 81), blue),
    ("Four to one", reduction, 3.12, (2.85, 103), orange),
]:
    shaft.annotate(name, xy=(speed_at_label, load * speed_at_label / ratio),
                   xytext=position, ha="center", va="center", color=color,
                   arrowprops=dict(arrowstyle="-", color=color, lw=.8, shrinkB=1))
for stall, ratio, color in [(50, reduction, orange), (200, reduction, orange), (200, 1, blue)]:
    watts = delivered(stall, ratio)
    point(shaft, ratio * watts / load, watts, color)
    point(drum, stall, watts, color)

drum.set_title("Power delivered to the load", fontsize=10, loc="left", color=ink)
drum.set(xlim=(45, 205), xticks=[50, 100, 125, 150, 200], xlabel="Motor stall torque (N·m)")
stall = np.linspace(50, 200, 601)
drum.plot(stall, delivered(stall, reduction), color=orange, lw=2, ls="--")
# The open endpoint marks stall, where direct drive cannot raise the load.
drum.plot(stall, delivered(stall, 1), color=blue, lw=2)
drum.plot(load, 0, "o", ms=5, mfc="white", mec=blue, clip_on=False)
drum.vlines(tie, 0, delivered(tie, 1), color=ink, linestyles=":", lw=1)
point(drum, tie, delivered(tie, 1), ink)
drum.annotate("Tie at 80 W", xy=(tie, 80), xytext=(57, 122), color=ink,
              arrowprops=dict(arrowstyle="-", color=ink, lw=.8, shrinkB=4))
label(drum, 142, 207, "Direct drive", blue)
label(drum, 174, 63, "Four to one", orange)
label(drum, 72, 23, "Direct drive\ncannot lift", blue)
assert np.isclose(delivered(tie, 1), delivered(tie, reduction))
assert np.allclose(delivered(np.array([50, tie, 200]), reduction), [50, 80, 87.5])
assert np.isnan(delivered(100, 1)) and delivered(200, 1) == 200
fig.savefig(root / "papers/cognitive-systems/transmission-power.pdf", metadata={"CreationDate": None})
