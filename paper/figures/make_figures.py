#!/usr/bin/env python3
"""Generate publication-grade 300-DPI figures for
`holbrook-quadratic-commuting-product-counterexample`.
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

NAVY = '#1B365D'
TEAL = '#1E7A7A'
AMBER = '#C87D20'
CRIMSON = '#B23A48'
SLATE = '#4A5568'
LIGHT_BG = '#F7F9FC'
GRID = '#DCE3EC'

# The hero is drawn at its printed size (0.96 linewidth = 470.71 pt wide,
# 134 pt tall), so every font size below is its size on the printed page.
# Legends sit under the axes so no legend box covers a bound circle or W(.).
HERO_W_PT = 470.71
HERO_H_PT = 134.0
HERO_DPI = 600
TITLE_PT = 7.4
LABEL_PT = 6.4
TICK_PT = 5.8
LEGEND_PT = 6.4
AX_Y0_PT = 42.0
AX_H_PT = 80.0
LEGEND_TOP_PT = 24.5
HERO_LEGEND = dict(loc='upper center', fontsize=LEGEND_PT, frameon=True,
                   facecolor='white', framealpha=0.95, edgecolor='#CBD5E1',
                   handlelength=1.5, handletextpad=0.4, columnspacing=0.9,
                   borderpad=0.35, labelspacing=0.25, borderaxespad=0.0)

plt.rcParams.update({
    'font.family': 'DejaVu Serif',
    'mathtext.fontset': 'dejavuserif',
    'axes.edgecolor': '#334155',
    'axes.linewidth': 0.9,
    'xtick.color': '#334155',
    'ytick.color': '#334155',
})

A_MAT = np.array([
    [20, 0, 9, 0],
    [0, 20, 0, 9],
    [0, 0, 20, 0],
    [0, 0, 0, 20],
], dtype=float)

B_MAT = np.array([
    [-4, 15, -4, 5],
    [-1, 7, -1, 0],
    [0, 0, -4, 15],
    [0, 0, -1, 7],
], dtype=float)

AB_MAT = A_MAT @ B_MAT


def numerical_range_boundary(M: np.ndarray, n_angles: int = 720) -> np.ndarray:
    """Exact boundary points of the convex numerical range W(M) via Kippenhahn supporting lines."""
    thetas = np.linspace(0.0, 2.0 * np.pi, n_angles, endpoint=False)
    pts = np.empty(n_angles, dtype=np.complex128)
    Mc = M.astype(np.complex128)
    for idx, th in enumerate(thetas):
        rot = np.exp(1j * th) * Mc
        H = 0.5 * (rot + rot.conj().T)
        evals, evecs = np.linalg.eigh(H)
        v = evecs[:, -1]
        pts[idx] = np.vdot(v, Mc @ v)
    return pts


def hero_axes(fig, x0_pt: float, w_pt: float):
    """Axes placed in printed points."""
    ax = fig.add_axes([x0_pt / HERO_W_PT, AX_Y0_PT / HERO_H_PT,
                       w_pt / HERO_W_PT, AX_H_PT / HERO_H_PT])
    ax.set_facecolor(LIGHT_BG)
    ax.tick_params(labelsize=TICK_PT, length=2.0, width=0.5, pad=1.5)
    for spine in ax.spines.values():
        spine.set_linewidth(0.6)
    ax.grid(True, color=GRID, lw=0.4)
    return ax


def hero_dress(ax, fig, cx_pt: float, title: str, ncol: int,
               order: list[str]) -> None:
    """Axis labels, title and a legend under the axes in the given order."""
    ax.set_xlabel(r'$\mathrm{Re}(z)$', fontsize=LABEL_PT, labelpad=1.0)
    ax.set_ylabel(r'$\mathrm{Im}(z)$', fontsize=LABEL_PT, labelpad=1.0)
    ax.set_title(title, fontsize=TITLE_PT, fontweight='bold', color=NAVY,
                 pad=2.5)
    handles = dict(zip(*reversed(ax.get_legend_handles_labels())))
    leg = ax.legend([handles[k] for k in order], order,
                    bbox_to_anchor=(cx_pt / HERO_W_PT,
                                    LEGEND_TOP_PT / HERO_H_PT),
                    bbox_transform=fig.transFigure, ncol=ncol,
                    **HERO_LEGEND)
    leg.get_frame().set_linewidth(0.4)


def build_hero():
    fig = plt.figure(figsize=(HERO_W_PT / 72.0, HERO_H_PT / 72.0),
                     dpi=HERO_DPI)
    fig.patch.set_facecolor('white')
    th = np.linspace(0, 2 * np.pi, 720)

    # --- Panel (a): Numerical range W(B) inside certified Ando disk |z| <= 11 ---
    ax = hero_axes(fig, 24.0, 80.0)
    b_pts = numerical_range_boundary(B_MAT, 720)
    b_closed = np.append(b_pts, b_pts[0])
    wB_val = float(np.max(np.abs(b_pts)))
    ax.plot(11.0 * np.cos(th), 11.0 * np.sin(th), '--', color=CRIMSON, lw=1.0,
            label='Ando bound')
    ax.fill(b_closed.real, b_closed.imag, facecolor='#DCE8F7', edgecolor=NAVY,
            lw=1.0, alpha=0.88, label=r'$W(B)$')
    # Eigenvalues of B: (3 +/- sqrt(61)) / 2 (multiplicity 2 each)
    eigs_B = [(3.0 + math.sqrt(61.0)) / 2.0, (3.0 - math.sqrt(61.0)) / 2.0]
    ax.scatter(eigs_B, [0.0, 0.0], s=12, color=AMBER, edgecolor='#1E293B',
               lw=0.4, zorder=5, label=r'$\sigma(B)$')
    ax.scatter([7.0], [0.0], marker='s', s=12, color=TEAL, edgecolor='white',
               lw=0.4, zorder=6, label=r'$e_2^* B e_2 = 7$')
    ax.axhline(0, color='#94A3B8', lw=0.4, zorder=1)
    ax.axvline(0, color='#94A3B8', lw=0.4, zorder=1)
    ax.set_xlim(-12.6, 12.6)
    ax.set_ylim(-12.6, 12.6)
    ax.set_aspect('equal')
    ax.set_xticks([-10, 0, 10])
    ax.set_yticks([-10, 0, 10])
    hero_dress(ax, fig, 63.0, r'(a) $W(B)$ Inside $|z| \leq 11$', 2,
               ['Ando bound', r'$\sigma(B)$', r'$W(B)$',
                r'$e_2^* B e_2 = 7$'])

    # --- Panel (b): Global view of W(AB) vs Holbrook threshold |z| = 275 ---
    ax = hero_axes(fig, 134.0, 80.0)
    ab_pts = numerical_range_boundary(AB_MAT, 720)
    ab_closed = np.append(ab_pts, ab_pts[0])
    wAB_val = float(np.max(np.abs(ab_pts)))
    x0_val = 1926.0 / 7.0
    ax.plot(275.0 * np.cos(th), 275.0 * np.sin(th), '--', color=CRIMSON, lw=1.0,
            label=r'$|z| = 275$')
    ax.fill(ab_closed.real, ab_closed.imag, facecolor='#DCE8F7', edgecolor=NAVY,
            lw=1.0, alpha=0.88, label=r'$W(AB)$')
    ax.scatter([x0_val], [0.0], s=14, color=TEAL, edgecolor='white', lw=0.4,
               zorder=6, label=r'witness $1926/7$')
    # Enlarged marker for where panel (c) looks; (c) itself spans 5.0 x 64.
    ax.add_patch(mpatches.Rectangle((259, -40), 32, 80, facecolor='none',
                                    edgecolor=AMBER, lw=0.8, linestyle=':',
                                    zorder=7, label='zoom (c)'))
    ax.axhline(0, color='#94A3B8', lw=0.4, zorder=1)
    ax.axvline(0, color='#94A3B8', lw=0.4, zorder=1)
    ax.set_xlim(-315, 315)
    ax.set_ylim(-315, 315)
    ax.set_aspect('equal')
    ax.set_xticks([-250, 0, 250])
    ax.set_yticks([-250, 0, 250])
    hero_dress(ax, fig, 175.5, r'(b) $W(AB)$ Exceeds $|z| = 275$', 2,
               [r'$|z| = 275$', r'witness $1926/7$',
                r'$W(AB)$', 'zoom (c)'])

    # --- Panel (c): Magnified protrusion at the positive real axis ---
    ax = hero_axes(fig, 243.0, 220.0)
    th_z = np.linspace(-0.16, 0.16, 400)
    r_275 = r'$|z| = \|A\| \cdot 11 = 275$'
    r_bound = rf'$|z| = \|A\|\,w(B) \approx {25.0 * wB_val:.2f}$'
    r_wab = rf'$w(AB) \approx {wAB_val:.3f}$'
    ax.plot(275.0 * np.cos(th_z), 275.0 * np.sin(th_z), '--', color=CRIMSON,
            lw=1.1, label=r_275)
    ax.plot(25.0 * wB_val * np.cos(th_z), 25.0 * wB_val * np.sin(th_z), ':',
            color=AMBER, lw=1.1,
            label=r_bound)
    ax.fill(ab_closed.real, ab_closed.imag, facecolor='#DCE8F7', edgecolor=NAVY,
            lw=1.1, alpha=0.88, label=r'$W(AB)$')
    ax.scatter([x0_val], [0.0], s=20, color=TEAL, edgecolor='white', lw=0.5,
               zorder=7, label=r'witness $1926/7$')
    ax.scatter([wAB_val], [0.0], marker='*', s=36, color=NAVY,
               edgecolor='white', lw=0.4, zorder=7,
               label=r_wab)
    # Label box only, no leader, in the empty upper right: it lies outside
    # W(AB) and outside both circles, clear of every plotted curve.
    ax.text(276.55, 20.0,
            'Certified gap\n' + r'$1926/7 - 275 = 1/7$', ha='center',
            va='center', fontsize=LEGEND_PT, fontweight='bold', color=TEAL,
            zorder=8, bbox=dict(boxstyle='round,pad=0.3', facecolor='white',
                                edgecolor=TEAL, alpha=0.94, lw=0.6))
    ax.axhline(0, color='#94A3B8', lw=0.4, zorder=1)
    ax.set_xlim(272.6, 277.6)
    ax.set_ylim(-32, 32)
    ax.set_xticks([273, 274, 275, 276, 277])
    ax.set_yticks([-20, -10, 0, 10, 20])
    hero_dress(ax, fig, 353.0, r'(c) Certified Protrusion $1926/7 > 275$', 3,
               [r_275, r_bound, r'$W(AB)$', r'witness $1926/7$',
                r_wab])
    return fig


def make_hero(out_path: Path) -> None:
    fig = build_hero()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    # Exact printed size: no tight bbox, so font sizes stay true.
    fig.savefig(out_path, dpi=HERO_DPI, facecolor='white')
    plt.close(fig)


def draw_card(
    ax, x: float, y: float, w: float, h: float,
    title: str, lines: list[str], color: str, fill: str
) -> None:
    box = mpatches.FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0.008,rounding_size=0.020',
        facecolor=fill, edgecolor=color, linewidth=1.7, zorder=2
    )
    ax.add_patch(box)
    header_h = 0.195
    hdr = mpatches.FancyBboxPatch(
        (x, y + h - header_h), w, header_h,
        boxstyle='round,pad=0.008,rounding_size=0.020',
        facecolor=color, edgecolor=color, linewidth=1.0, zorder=3
    )
    ax.add_patch(hdr)
    ax.text(x + w / 2, y + h - header_h / 2, title, ha='center', va='center',
            fontsize=10.2, fontweight='bold', color='white', zorder=4)
    y_cursor = y + h - header_h - 0.085
    for line in lines:
        ax.text(x + 0.009, y_cursor, line, ha='left', va='top',
                fontsize=9.2, color='#1E293B', zorder=4)
        y_cursor -= 0.148


def make_architecture(out_path: Path) -> None:
    fig, ax = plt.subplots(figsize=(13.6, 3.65), dpi=300)
    fig.patch.set_facecolor('white')
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')

    draw_card(
        ax, 0.014, 0.06, 0.207, 0.88,
        r'1. Quadratic $A$ ($\|A\|=25$)',
        [
            r'$A = 20 I_4 + 9(J_2 \otimes I_2)$',
            r'$(A - 20 I_4)^2 = 0$, $AB = BA$',
            r'$625\|x\|^2 - \|Ax\|^2 = \|Kx\|^2$',
            r'Attained at $(4,0,5,0)/\sqrt{41}$',
        ],
        NAVY, '#EEF3FA'
    )
    draw_card(
        ax, 0.269, 0.06, 0.207, 0.88,
        r'2. Ando Dilation ($w(B)\leq 11$)',
        [
            r'$8 \times 8$ block $M = \mathrm{Ando}(B, H, 11)$',
            r'Exact rational $M = L D L^T$',
            r'All 8 pivots $D_k > 0$ ($\min \approx 0.112$)',
            r'Phase trick $\Rightarrow |x^*Bx| \leq 11\|x\|^2$',
        ],
        TEAL, '#EBF7F7'
    )
    draw_card(
        ax, 0.524, 0.06, 0.207, 0.88,
        r'3. Witness ($w(AB)\geq \frac{1926}{7}$)',
        [
            r'$x_0 = (4, 6, 2, 7)/\sqrt{105}$',
            r'$x_0^*(AB)x_0 = \frac{28890}{105} = \frac{1926}{7}$',
            r'$\frac{1926}{7} > 275 = \|A\|\cdot 11$',
            r'Ratio $\geq \frac{1926}{1925} > 1$ ($w(B) \geq 7$)',
        ],
        AMBER, '#FDF6EC'
    )
    draw_card(
        ax, 0.779, 0.06, 0.207, 0.88,
        r'4. All $n \geq 4$ & Lean 4',
        [
            r'$A_n = A \oplus 20 I_{n-4}$, $B_n = B \oplus 0$',
            r'Preserves $\|A_n\| \leq 25, w(B_n) \leq 11$',
            r'4 of 4 theorems in pure Lean 4',
            r'0 sorry, 0 native_decide, std. axioms',
        ],
        CRIMSON, '#FCEFF1'
    )

    arrow_kw = dict(arrowstyle='-|>,head_length=0.6,head_width=0.38',
                    color='#334155', lw=1.9, zorder=5)
    for x0, x1 in [(0.231, 0.259), (0.486, 0.514), (0.741, 0.769)]:
        ax.annotate('', xy=(x1, 0.50), xytext=(x0, 0.50), arrowprops=arrow_kw)

    fig.tight_layout(pad=0.4)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)


def main() -> None:
    figdir = Path(__file__).resolve().parent
    make_hero(figdir / 'hero_graphic.png')
    make_architecture(figdir / 'architecture.png')
    print('FIGURES GENERATED')


if __name__ == '__main__':
    main()
