"""Generate publication-quality figures for DB131 (arXiv:2009.02535v3 disproof)."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    'mathtext.fontset': 'stixsans',
    'axes.edgecolor': '#334155',
    'axes.linewidth': 0.85,
})

NAVY = '#1B365D'
TEAL = '#0F766E'
AMBER = '#B45309'
CRIMSON = '#B91C1C'
SLATE = '#475569'
SKIP_BLUE = '#64748B'
LIGHT_NAVY = '#EEF2F7'
LIGHT_TEAL = '#ECFDF5'
LIGHT_AMBER = '#FEF3C7'
LIGHT_RED = '#FEF2F2'
GRAY_BG = '#F8FAFC'


def draw_box(
    ax,
    x: float,
    y: float,
    w: float,
    h: float,
    text: str,
    *,
    fc: str = LIGHT_NAVY,
    ec: str = NAVY,
    tc: str = '#0F172A',
    fs: float = 8.4,
    lw: float = 1.15,
    bold: bool = False,
    zorder: int = 3,
) -> None:
    box = FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle='round,pad=0.02,rounding_size=0.06',
        facecolor=fc,
        edgecolor=ec,
        linewidth=lw,
        zorder=zorder,
    )
    ax.add_patch(box)
    ax.text(
        x + w / 2,
        y + h / 2,
        text,
        ha='center',
        va='center',
        fontsize=fs,
        color=tc,
        fontweight='bold' if bold else 'normal',
        linespacing=1.18,
        zorder=zorder + 1,
    )


def make_hero(out_path: Path) -> None:
    """Three-panel graphical abstract for page 1."""
    fig, axes = plt.subplots(
        1, 3, figsize=(11.8, 3.45), dpi=300,
        gridspec_kw={'width_ratios': [1.34, 1.00, 1.06], 'wspace': 0.27},
    )

    # Panel (a): Shared-singleton architecture S_13
    ax = axes[0]
    ax.set_xlim(0, 10.7)
    ax.set_ylim(0, 5.55)
    ax.axis('off')
    ax.set_title('(a) Shared-singleton architecture $S_{13}$ (43 gates)',
                 fontsize=10.1, fontweight='bold', color=NAVY, pad=7)

    # Bottom row: 3 blocks + shared z cleanly separated
    in_boxes = [
        (0.10, 2.38, r'$B_0$: $x_0$–$x_3$', GRAY_BG, SLATE, '#0F172A', False),
        (2.70, 2.38, r'$B_1$: $x_4$–$x_7$', GRAY_BG, SLATE, '#0F172A', False),
        (5.30, 2.38, r'$B_2$: $x_8$–$x_{11}$', GRAY_BG, SLATE, '#0F172A', False),
        (7.90, 2.68, r'Shared $z=x_{12}$', LIGHT_AMBER, AMBER, '#78350F', True),
    ]
    for bx, bw, lbl, fc, ec, tc, bld in in_boxes:
        draw_box(ax, bx, 0.16, bw, 0.70, lbl, fc=fc, ec=ec, tc=tc, fs=8.0,
                 bold=bld)

    # Middle row: 3 symmetric 9-gate block gadgets
    gb_specs = [
        (0.10, 3.30, 'Block $b=0$ (9 gates)\n$P_0$, 4 LOOs$+z$'),
        (3.68, 3.30, 'Block $b=1$ (9 gates)\n$P_1$, 4 LOOs$+z$'),
        (7.26, 3.32, 'Block $b=2$ (9 gates)\n$P_2$, 4 LOOs$+z$'),
    ]
    in_centers = [1.29, 3.89, 6.49]
    for (gx, gw, lbl), icx in zip(gb_specs, in_centers):
        draw_box(ax, gx, 1.56, gw, 0.96, lbl, fc=LIGHT_NAVY, ec=NAVY, fs=7.8)
        ax.annotate('', xy=(gx + gw * 0.34, 1.54), xytext=(icx, 0.88),
                    arrowprops={'arrowstyle': '->', 'color': SLATE, 'lw': 1.1},
                    zorder=2)
        ax.annotate('', xy=(gx + gw * 0.72, 1.54), xytext=(9.24, 0.88),
                    arrowprops={'arrowstyle': '->', 'color': AMBER, 'lw': 1.1,
                                'ls': '--'},
                    zorder=2)

    # Level 3 inter-block pair products
    draw_box(ax, 0.10, 3.00, 10.48, 0.86,
             'Level 3: Pair products $Q_{01}, Q_{02}, Q_{12}$ (3 gates)\n'
             '+ 12 block leave-one-outs $L_{b,r}$ (with $z$)',
             fc=LIGHT_TEAL, ec=TEAL, fs=7.9)
    for gx, gw, _ in gb_specs:
        ax.annotate('', xy=(gx + gw / 2, 2.98), xytext=(gx + gw / 2, 2.54),
                    arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.1},
                    zorder=2)

    # Level 4 outputs
    draw_box(ax, 0.10, 4.30, 10.48, 0.96,
             'Level 4: 13 outputs $y_0,\\dots,y_{12}$ (13 gates)\n'
             r'$c(S_{13}) = 27 + 3 + 13 = 43$, $l(S_{13}) = 4$, $\pi(S_{13}) = 5$',
             fc='#DBEAFE', ec=NAVY, fs=8.2, bold=True)
    ax.annotate('', xy=(5.34, 4.28), xytext=(5.34, 3.88),
                arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.2},
                zorder=2)

    # Panel (b): Complexity-latency trade-off at n = 13
    ax = axes[1]
    taus = [4, 5, 6, 7]
    phis = [45, 36, 33, 33]
    ax.plot(taus, phis, '-o', color=NAVY, lw=2.1, ms=6.6,
            label=r'Construction 4 $\varphi(13,\tau)$', zorder=3)
    ax.scatter([4], [43], s=95, color=CRIMSON, marker='D', zorder=5,
               label=r'Counterexample $S_{13}$ (43)')
    ax.axhline(33, color=SLATE, ls=':', lw=1.2, zorder=1)
    ax.text(7.12, 31.6, r'Unconstrained min $3n-6=33$',
            ha='right', va='top', fontsize=8.0, color=SLATE)
    ax.annotate('2 fewer gates\n(43 < 45)',
                xy=(4.00, 42.35), xytext=(3.64, 34.8),
                fontsize=8.3, fontweight='bold', color=CRIMSON, ha='left',
                arrowprops={'arrowstyle': '->', 'color': CRIMSON, 'lw': 1.25})
    ax.annotate(r'$(4, 45)$', xy=(4, 45), xytext=(4.12, 45.8),
                fontsize=8.4, color=NAVY, fontweight='bold')
    ax.annotate(r'$(5, 36)$', xy=(5, 36), xytext=(5.12, 36.8),
                fontsize=8.3, color=NAVY)
    ax.annotate(r'$(6, 33)$', xy=(6, 33), xytext=(5.82, 34.2),
                fontsize=8.3, color=NAVY)
    ax.set_xlim(3.55, 7.25)
    ax.set_ylim(28.8, 48.6)
    ax.set_xticks([4, 5, 6, 7])
    ax.tick_params(labelsize=8.4)
    ax.set_xlabel(r'Latency bound $\tau$', fontsize=9.4, color='#1E293B')
    ax.set_ylabel(r'Computation nodes $c(S)$', fontsize=9.4, color='#1E293B')
    ax.set_title(r'(b) Trade-off curve at $n=13$',
                 fontsize=10.1, fontweight='bold', color=NAVY, pad=7)
    ax.grid(True, linestyle='--', alpha=0.35, color='#94A3B8')
    ax.legend(loc='upper right', fontsize=7.8, frameon=True, facecolor='white',
              edgecolor='#CBD5E1')

    # Panel (c): Exhaustive (E5) feasibility pruning at (13, 4)
    ax = axes[2]
    cats = ['$S_{13}$\n(ours)',
            '(E5) $\\{6,7\\}$\n(min, $n_0=2$)',
            '(E5) $\\{5,8\\}$\n(min, $n_0=2$)',
            '$n_0\\geq 3$\n(all splits)']
    vals = [43, 45, 46, 0]
    colors = [CRIMSON, NAVY, '#3B6EA5', '#CBD5E1']
    ax.bar(range(4), vals, width=0.58, color=colors,
           edgecolor=['#7F1D1D', NAVY, '#1E3A5F', SLATE], linewidth=1.05)
    ax.axhline(45, color=NAVY, ls='--', lw=1.1, alpha=0.75)
    ax.text(0, 43.35, '43', ha='center', va='bottom', fontsize=9.4,
            fontweight='bold', color=CRIMSON)
    ax.text(1, 45.35, '45', ha='center', va='bottom', fontsize=9.4,
            fontweight='bold', color=NAVY)
    ax.text(2, 46.35, '46', ha='center', va='bottom', fontsize=9.1,
            color='#1E3A5F', fontweight='bold')
    draw_box(ax, 2.54, 38.8, 0.92, 5.4, 'Infeasible\nunder\n(E5)',
             fc=LIGHT_RED, ec=CRIMSON, tc=CRIMSON, fs=7.7, bold=True)
    ax.set_xlim(-0.55, 3.65)
    ax.set_xticks(range(4))
    ax.set_xticklabels(cats, fontsize=8.0)
    ax.tick_params(axis='y', labelsize=8.4)
    ax.set_ylim(36, 49.4)
    ax.set_ylabel('Complexity (gates)', fontsize=9.4, color='#1E293B')
    ax.set_title(r'(c) Exhaustive (E5) audit at $(13,4)$',
                 fontsize=10.1, fontweight='bold', color=NAVY, pad=7)
    ax.grid(True, axis='y', linestyle='--', alpha=0.35, color='#94A3B8')

    fig.subplots_adjust(left=0.02, right=0.985, top=0.87, bottom=0.19, wspace=0.28)
    fig.savefig(out_path, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)


def make_gadget_dag(out_path: Path) -> None:
    """Body Figure 1: layered level-0..4 schematic of Block 0 gadget + level 3-4 wiring."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.3, 3.65), dpi=300,
        gridspec_kw={'width_ratios': [1.30, 1.04], 'wspace': 0.13},
    )

    # Left panel: 9-gate Block 0 gadget on B_0 = {x0,x1,x2,x3} union {z = x12}
    # L3 nodes ordered L_{0,1}, L_{0,0}, L_{0,3}, L_{0,2} directly above x0..x3
    # so all four L0->L3 skip edges route cleanly in open corridors with zero box crossings.
    ax1.set_xlim(-0.62, 10.10)
    ax1.set_ylim(-0.30, 5.12)
    ax1.axis('off')
    ax1.set_title(
        r'(a) Symmetric 9-gate gadget for $B_0=\{x_0,x_1,x_2,x_3\}$ + shared $z=x_{12}$',
        fontsize=9.5, fontweight='bold', color=NAVY, pad=7,
    )

    for lv, y in [(0, 0.22), (1, 1.48), (2, 2.76), (3, 4.15)]:
        ax1.text(-0.56, y + 0.31, f'L{lv}', fontsize=8.3, fontweight='bold',
                 color=SLATE, ha='left', va='center')

    bw, bh = 1.52, 0.62
    pos = {
        'x0': (0.35, 0.22), 'x1': (2.25, 0.22), 'z': (4.15, 0.22),
        'x2': (6.05, 0.22), 'x3': (7.95, 0.22),
        'u0': (1.30, 1.48), 'v0': (7.00, 1.48),
        'u0p': (1.30, 2.76), 'P0': (4.15, 2.76), 'v0p': (7.00, 2.76),
        'L1': (0.35, 4.15), 'L0': (2.35, 4.15),
        'L3': (5.95, 4.15), 'L2': (7.95, 4.15),
    }
    specs = {
        'x0': (r'$x_0$', GRAY_BG, SLATE),
        'x1': (r'$x_1$', GRAY_BG, SLATE),
        'z':  (r'$z = x_{12}$', LIGHT_AMBER, AMBER),
        'x2': (r'$x_2$', GRAY_BG, SLATE),
        'x3': (r'$x_3$', GRAY_BG, SLATE),
        'u0': (r'$u_0$ ($v_{13}$)' + '\n' + r'$\{0,1\}$', LIGHT_NAVY, NAVY),
        'v0': (r'$v_0$ ($v_{14}$)' + '\n' + r'$\{2,3\}$', LIGHT_NAVY, NAVY),
        'u0p': (r'$u_0^+$ ($v_{16}$)' + '\n' + r'$\{0,1,z\}$', LIGHT_AMBER, AMBER),
        'P0': (r'$P_0$ ($v_{15}$)' + '\n' + r'$\{0,1,2,3\}$', LIGHT_TEAL, TEAL),
        'v0p': (r'$v_0^+$ ($v_{17}$)' + '\n' + r'$\{2,3,z\}$', LIGHT_AMBER, AMBER),
        'L1': (r'$L_{0,1}$ ($v_{19}$)' + '\n' + r'$\{0,2,3,z\}$', '#DBEAFE', NAVY),
        'L0': (r'$L_{0,0}$ ($v_{18}$)' + '\n' + r'$\{1,2,3,z\}$', '#DBEAFE', NAVY),
        'L3': (r'$L_{0,3}$ ($v_{21}$)' + '\n' + r'$\{0,1,2,z\}$', '#DBEAFE', NAVY),
        'L2': (r'$L_{0,2}$ ($v_{20}$)' + '\n' + r'$\{0,1,3,z\}$', '#DBEAFE', NAVY),
    }

    # Standard adjacent-level and L0->L2 edges (anchored cleanly to box borders)
    direct_edges = [
        ('x0', 0.65, 'u0', 0.30, SLATE),
        ('x1', 0.35, 'u0', 0.70, SLATE),
        ('x2', 0.65, 'v0', 0.30, SLATE),
        ('x3', 0.35, 'v0', 0.70, SLATE),
        ('u0', 0.75, 'P0', 0.25, TEAL),
        ('v0', 0.25, 'P0', 0.75, TEAL),
        ('u0', 0.45, 'u0p', 0.45, AMBER),
        ('z',  0.22, 'u0p', 0.80, AMBER),
        ('z',  0.78, 'v0p', 0.20, AMBER),
        ('v0', 0.55, 'v0p', 0.55, AMBER),
        ('v0p', 0.25, 'L1', 0.75, NAVY),
        ('v0p', 0.40, 'L0', 0.70, NAVY),
        ('u0p', 0.60, 'L3', 0.30, NAVY),
        ('u0p', 0.75, 'L2', 0.25, NAVY),
    ]
    for src, sf, dst, df, col in direct_edges:
        sx, sy = pos[src]
        dx, dy = pos[dst]
        ax1.annotate(
            '',
            xy=(dx + bw * df, dy - 0.01),
            xytext=(sx + bw * sf, sy + bh + 0.01),
            arrowprops={'arrowstyle': '->', 'color': col, 'lw': 1.15,
                        'shrinkA': 0, 'shrinkB': 0},
            zorder=2,
        )

    # Four L0->L3 skip edges curved cleanly in open corridors (zero box crossings)
    skip_edges = [
        ('x0', 0.18, 'L1', 0.18, -0.24),  # far-left outer corridor
        ('x1', 0.78, 'L0', 0.78, 0.17),   # inner-left corridor between u0/u0p and P0
        ('x2', 0.22, 'L3', 0.22, -0.17),  # inner-right corridor between P0 and v0/v0p
        ('x3', 0.82, 'L2', 0.82, 0.24),   # far-right outer corridor
    ]
    for src, sf, dst, df, rad in skip_edges:
        sx, sy = pos[src]
        dx, dy = pos[dst]
        ax1.annotate(
            '',
            xy=(dx + bw * df, dy - 0.01),
            xytext=(sx + bw * sf, sy + bh + 0.01),
            arrowprops={
                'arrowstyle': '->',
                'color': SKIP_BLUE,
                'lw': 1.05,
                'ls': '--',
                'connectionstyle': f'arc3,rad={rad}',
                'shrinkA': 0,
                'shrinkB': 0,
            },
            zorder=2,
        )

    for k, (x, y) in pos.items():
        lbl, fc, ec = specs[k]
        draw_box(ax1, x, y, bw, bh, lbl, fc=fc, ec=ec, fs=7.5,
                 bold=(k in ('z', 'P0')))

    # Right panel: Inter-block assembly (Levels 2 -> 3 -> 4), symmetric level 2-to-3 wiring (edges cross)
    ax2.set_xlim(0, 9.35)
    ax2.set_ylim(-0.30, 5.12)
    ax2.axis('off')
    ax2.set_title(r'(b) Inter-block wiring & level-4 outputs ($3+13=16$ gates)',
                  fontsize=9.5, fontweight='bold', color=NAVY, pad=7)

    for lv, y in [(2, 0.32), (3, 1.92), (4, 3.74)]:
        ax2.text(0.02, y + 0.36, f'L{lv}', fontsize=8.3, fontweight='bold',
                 color=SLATE, ha='left', va='center')

    # L2 block products P_0, P_1, P_2
    ppos = {'P0': (0.82, 0.32), 'P1': (3.56, 0.32), 'P2': (6.30, 0.32)}
    for idx, (name, (x, y)) in enumerate(ppos.items()):
        draw_box(ax2, x, y, 2.02, 0.72,
                 f'$P_{idx}$ (height 2)\nleaves $B_{idx}$',
                 fc=LIGHT_TEAL, ec=TEAL, fs=7.8, bold=True)

    # L3 pair products Q_12, Q_02, Q_01
    qpos = {'Q12': (0.82, 1.92), 'Q02': (3.56, 1.92), 'Q01': (6.30, 1.92)}
    qlbl = {
        'Q12': r'$Q_{12}$ ($v_{42}$)' + '\n' + r'$B_1\cup B_2$',
        'Q02': r'$Q_{02}$ ($v_{41}$)' + '\n' + r'$B_0\cup B_2$',
        'Q01': r'$Q_{01}$ ($v_{40}$)' + '\n' + r'$B_0\cup B_1$',
    }
    for src, dst in [('P1', 'Q12'), ('P2', 'Q12'), ('P0', 'Q02'),
                     ('P2', 'Q02'), ('P0', 'Q01'), ('P1', 'Q01')]:
        sx, sy = ppos[src]
        dx, dy = qpos[dst]
        ax2.annotate('', xy=(dx + 1.01, dy - 0.02), xytext=(sx + 1.01, sy + 0.74),
                     arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.1},
                     zorder=2)
    for name, (x, y) in qpos.items():
        draw_box(ax2, x, y, 2.02, 0.74, qlbl[name], fc=LIGHT_NAVY, ec=NAVY,
                 fs=7.8)

    # L4 output groups
    opos = [
        (0.62, 3.74, 1.92, '$y_0$–$y_3$\n' + r'$(Q_{12}, L_{0,r})$', 'Q12'),
        (2.74, 3.74, 1.92, '$y_4$–$y_7$\n' + r'$(Q_{02}, L_{1,r})$', 'Q02'),
        (4.86, 3.74, 1.92, '$y_8$–$y_{11}$\n' + r'$(Q_{01}, L_{2,r})$', 'Q01'),
        (6.98, 3.74, 1.78, r'$y_{12}$ ($v_{55}$)' + '\n' + r'$(Q_{01}, P_2)$', 'Q01'),
    ]
    for x, y, w, lbl, src in opos:
        sx, sy = qpos[src]
        ax2.annotate('', xy=(x + w / 2, y - 0.02), xytext=(sx + 1.01, sy + 0.76),
                     arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.1},
                     zorder=2)
        draw_box(ax2, x, y, w, 0.84, lbl, fc='#DBEAFE', ec=NAVY, fs=7.7,
                 bold=(lbl.startswith(r'$y_{12}')))

    # Direct arrow P_2 -> y_12 curving neatly along the widened right margin
    ax2.annotate('', xy=(8.32, 3.72), xytext=(8.34, 0.70),
                 arrowprops={'arrowstyle': '->', 'color': AMBER, 'lw': 1.2,
                             'connectionstyle': 'arc3,rad=0.20', 'ls': '--'},
                 zorder=2)
    ax2.text(8.86, 2.28, r'$P_2$', fontsize=8.4, color=AMBER, fontweight='bold')

    fig.subplots_adjust(left=0.02, right=0.985, top=0.89, bottom=0.06, wspace=0.13)
    fig.savefig(out_path, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)


def main() -> None:
    fig_dir = Path(__file__).resolve().parent / 'figures'
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_hero(fig_dir / 'hero_graphic.png')
    make_gadget_dag(fig_dir / 'gadget_dag.png')
    print('Wrote figures:', sorted(p.name for p in fig_dir.glob('*.png')))


if __name__ == '__main__':
    main()
