"""Render the serial-time counterexample in Proof.CognitiveAdvantage."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

root = Path(__file__).resolve().parents[1]
compute = np.linspace(1, 4, 250)
methods = [
    ("Reference", 8, 1, "#34495e", "-"),
    ("Look up results", 2, 4, "#9a4e1c", "--"),
    ("Skip redundant comparisons", 5, 1, "#006d77", "-."),
]
fig, ax = plt.subplots(figsize=(6.3, 2.7), layout="constrained")
for name, operations, transferred, color, style in methods:
    time = operations / compute + transferred  # bandwidth fixed at 1 byte/s
    ax.plot(compute, time, label=name, color=color, linestyle=style, linewidth=2)
ax.plot(2, 5, marker="o", color="#34495e", markersize=4)
ax.annotate("Lookup and reference tie", xy=(2, 5), xytext=(2.17, 6.7),
            fontsize=8, arrowprops={"arrowstyle": "-", "color": "#56616a"})
ax.set(xlabel="Compute rate (operations/s)", ylabel="Time per correct list (s)",
       xticks=[1, 2, 3, 4], yticks=[2, 4, 6, 8], xlim=(0.95, 4.05), ylim=(1.7, 9.4))
ax.grid(axis="y", alpha=0.18)
ax.spines[["right", "top"]].set_visible(False)
ax.legend(frameon=False, fontsize=8, loc="upper right")
fig.savefig(root / "papers/cognitive-systems/transfer-times.pdf", metadata={"CreationDate": None})
