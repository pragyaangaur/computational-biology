"""Generate the small, reproducible figures shown in the research READMEs."""
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
from matplotlib.patches import FancyArrowPatch, Patch

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'figures'
BLUE, GREEN, RED, INK, MUTED = '#1554a3', '#157f79', '#b8474d', '#182b3a', '#526474'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 11, 'axes.labelcolor': INK,
                     'xtick.color': MUTED, 'ytick.color': MUTED, 'text.color': INK})


def psi(gamma, x):
    return x * math.exp(-gamma * math.log(x)) * -math.expm1(-gamma * math.log1p(1/x))


def threshold(i):
    lo, hi = 1e-7, 1.0
    for _ in range(70):
        mid = (lo + hi) / 2
        if psi(mid, i+2) > psi(mid, i+1):
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def threshold_panel(ax):
    values = [threshold(i) for i in range(16)]
    ax.plot(range(len(values)), values, color=BLUE, lw=2.4, marker='o', markersize=5)
    ax.scatter([0], [values[0]], color=GREEN, s=72, zorder=5)
    ax.annotate(rf'$\gamma_0 \approx {values[0]:.10f}$', (0, values[0]), xytext=(2.1, .27),
                arrowprops={'arrowstyle': '-', 'color': GREEN}, color=GREEN, fontweight='bold')
    ax.axhline(0.3663732586, color=MUTED, linestyle='--', lw=1.2)
    ax.text(15, .371, 'Earlier sufficient bound', ha='right', va='bottom', fontsize=9, color=MUTED)
    ax.set(xlabel='Adjacent crossing index $i$', ylabel='Critical growth-rate ratio $\\gamma_i$',
           xlim=(-.4, 15.6), ylim=(0, .42))
    ax.set_title('Luria–Delbrück mutation laws', loc='left', fontweight='bold', pad=12)
    ax.grid(axis='y', alpha=.18)
    ax.spines[['top','right']].set_visible(False)


def signed_matrix(ax, rows):
    matrix = [[1 if j in r['positive'] else -1 if j in r['negative'] else 0
               for j in range(len(rows))] for r in rows]
    cmap = ListedColormap([RED, '#f5f7f8', BLUE])
    ax.imshow(matrix, cmap=cmap, norm=BoundaryNorm([-1.5,-.5,.5,1.5], cmap.N), interpolation='none')
    ax.set_xticks(range(12), [str(i) for i in range(12)])
    ax.set_yticks(range(12), [str(i) for i in range(12)])
    ax.set(xlabel='Source coordinate', ylabel='Target coordinate')
    ax.set_title('Ruet’s 12-coordinate and-net', loc='left', fontweight='bold', pad=12)
    ax.set_xticks([i-.5 for i in range(13)], minor=True)
    ax.set_yticks([i-.5 for i in range(13)], minor=True)
    ax.grid(which='minor', color='white', linewidth=.8)
    ax.tick_params(which='minor', bottom=False, left=False)
    ax.spines[:].set_visible(False)
    ax.legend(handles=[Patch(color=BLUE, label='Positive input'), Patch(color=RED, label='Negative input')],
              loc='upper center', bbox_to_anchor=(.5,-.16), ncol=2, frameon=False, fontsize=9)


def network_panel(ax, rows):
    positions = {}
    for group in range(4):
        angle = math.pi/2 - group*math.pi/2
        positions[group] = (1.05*math.cos(angle), 1.05*math.sin(angle))
        for node, delta in [(4+2*group,-.28),(5+2*group,.28)]:
            positions[node] = (2.15*math.cos(angle+delta), 2.15*math.sin(angle+delta))
    for target, row in enumerate(rows):
        for sign, color, curvature in [('positive', BLUE, .08), ('negative', RED, -.18)]:
            for source in row[sign]:
                edge = FancyArrowPatch(positions[source], positions[target], arrowstyle='-|>', mutation_scale=11,
                                       connectionstyle=f'arc3,rad={curvature}', color=color,
                                       alpha=.72, lw=1.35, shrinkA=13, shrinkB=13)
                ax.add_patch(edge)
    for i, pos in positions.items():
        ax.scatter([pos[0]],[pos[1]], s=390, color='#e6f2f0' if i<4 else '#e8eff9',
                   edgecolor=GREEN if i<4 else BLUE, linewidth=1.5, zorder=3)
        ax.text(*pos, str(i), ha='center', va='center', fontsize=10, fontweight='bold', zorder=4)
    ax.set(aspect='equal', xlim=(-2.5,2.5), ylim=(-2.5,2.5))
    ax.set_axis_off()
    ax.set_title('Signed regulatory graph', loc='left', fontweight='bold', pad=8)


def save(fig, filename):
    fig.savefig(OUT / filename, dpi=155, bbox_inches='tight', facecolor='white', pad_inches=.16)
    plt.close(fig)


rows = json.loads((ROOT/'and-nets'/'ruet-12.json').read_text())['rows']
fig, axes = plt.subplots(1, 2, figsize=(11,4.8), gridspec_kw={'width_ratios':[1.35,1]}, layout='constrained')
threshold_panel(axes[0])
signed_matrix(axes[1], rows)
save(fig, 'research-overview.png')
fig, ax = plt.subplots(figsize=(7.6,4.3), layout='constrained')
threshold_panel(ax)
save(fig, 'luria-thresholds.png')
fig, axes = plt.subplots(1,2, figsize=(10.3,5.1), layout='constrained')
network_panel(axes[0], rows)
signed_matrix(axes[1], rows)
save(fig, 'ruet-network.png')
