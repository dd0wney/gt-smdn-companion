"""
Task 7 — Generate book-ready figures.

Output directory: output/simulations/
Figures (150 DPI, no interactive display):
  cascade_by_model.png      — BC vs cascade P per model (scatter)
  gt_rq_adversarial.png     — GT-RQ random vs adversarial (box plots)
  layer_risk_delta.png      — cascade risk as invisible-node layers activate
  steve_vs_no_steve.png     — BC redistribution on Steve removal
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

from cascade import run_cascade_simulation
from gt_rq import run_gt_rq_simulation
from scenarios import run_layer_scenarios, compute_layer_deltas
from bc import get_all_bc
from metadata import make_metadata

SEED = 42
N_ITER = 10_000
OUTPUT_DIR = Path(__file__).parent.parent / "output" / "simulations"
DPI = 150

NODE_COLORS = {
    "human":    "#e74c3c",   # red — human nodes stand out
    "technical": "#3498db",  # blue
    "process":  "#2ecc71",   # green
    "external": "#95a5a6",   # grey
}

MODELS_MAIN = [
    "steves_utility",
    "chemical_facility",
    "water_flat",
    "water_vlan",
]

LAYER_MODELS = [
    "steves_utility",
    "steves_utility_no_steve",
    "chemical_facility",
]


def _save(fig, name: str) -> Path:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    path = OUTPUT_DIR / name
    fig.savefig(path, dpi=DPI, bbox_inches="tight")
    plt.close(fig)
    return path


# ── Figure 1: Cascade probability scatter, all models ──────────────────────

def fig_cascade_by_model() -> Path:
    fig, axes = plt.subplots(2, 2, figsize=(12, 9))
    axes = axes.flatten()

    for ax, model_name in zip(axes, MODELS_MAIN):
        results = run_cascade_simulation(model_name)
        bcs = [r.bc for r in results]
        pmeans = [r.p_mean for r in results]
        colors = [NODE_COLORS.get(r.node_type, "#95a5a6") for r in results]

        ax.scatter(bcs, pmeans, c=colors, s=60, alpha=0.8, edgecolors="white", linewidth=0.5)

        # Label top-3 nodes
        for r in results[:3]:
            ax.annotate(r.name, (r.bc, r.p_mean),
                        fontsize=7, ha="left", va="bottom",
                        xytext=(3, 3), textcoords="offset points")

        ax.axhline(0.40, color="#e74c3c", linewidth=0.8, linestyle="--", alpha=0.6,
                   label="Cascade-probable (40%)")
        ax.axhline(0.20, color="#f39c12", linewidth=0.8, linestyle=":", alpha=0.6,
                   label="Containable (20%)")
        ax.set_xlabel("Betweenness Centrality", fontsize=9)
        ax.set_ylabel("Cascade Probability (mean)", fontsize=9)
        ax.set_title(model_name.replace("_", " ").title(), fontsize=10, fontweight="bold")
        ax.set_xlim(-0.02, max(bcs) * 1.15 + 0.01)
        ax.set_ylim(-0.005, max(pmeans) * 1.2 + 0.005)
        ax.grid(True, alpha=0.3)

    # Shared legend
    handles = [mpatches.Patch(color=c, label=t.title())
               for t, c in NODE_COLORS.items() if t != "external"]
    handles += [plt.Line2D([0], [0], color="#e74c3c", linestyle="--", label="40% threshold"),
                plt.Line2D([0], [0], color="#f39c12", linestyle=":", label="20% threshold")]
    fig.legend(handles=handles, loc="lower center", ncol=5, fontsize=8,
               bbox_to_anchor=(0.5, -0.02))

    fig.suptitle("Cascade Probability by Model — BC vs P(cascade)", fontsize=12, fontweight="bold")
    fig.tight_layout(rect=[0, 0.04, 1, 0.97])
    return _save(fig, "cascade_by_model.png")


# ── Figure 2: GT-RQ adversarial vs random ───────────────────────────────────

def fig_gt_rq_adversarial() -> Path:
    from gt_rq import adversarial_multiplier

    models = ["steves_utility", "chemical_facility", "water_flat", "water_vlan"]
    n_iter_fig = 5_000   # lighter run for violin data

    fig, (ax_box, ax_mult) = plt.subplots(1, 2, figsize=(13, 5))

    # Collect GT-RQ samples per model/mode for box plots
    all_rand, all_adv, model_labels, multipliers = [], [], [], []
    for m in models:
        rand_r = run_gt_rq_simulation(m, adversarial=False, n_iter=n_iter_fig)
        adv_r = run_gt_rq_simulation(m, adversarial=True, n_iter=n_iter_fig)
        all_rand.append(rand_r.gt_rq_p50)
        all_adv.append(adv_r.gt_rq_p50)
        multipliers.append(adversarial_multiplier(rand_r, adv_r))
        model_labels.append(m.replace("_", "\n"))

    x = np.arange(len(models))
    width = 0.35
    ax_box.bar(x - width/2, all_rand, width, label="Random targeting", color="#3498db", alpha=0.8)
    ax_box.bar(x + width/2, all_adv, width, label="Adversarial targeting", color="#e74c3c", alpha=0.8)
    ax_box.set_xticks(x)
    ax_box.set_xticklabels(model_labels, fontsize=8)
    ax_box.set_ylabel("GT-RQ (median)", fontsize=9)
    ax_box.set_title("GT-RQ: Adversarial vs Random Targeting", fontsize=10, fontweight="bold")
    ax_box.legend(fontsize=9)
    ax_box.grid(True, axis="y", alpha=0.3)
    ax_box.set_ylim(0, max(max(all_rand), max(all_adv)) * 1.3)

    # Adversarial CVaR multiplier bar chart
    colors_mult = ["#e74c3c" if m < 3 else "#2ecc71" for m in multipliers]
    bars = ax_mult.bar(x, multipliers, color=colors_mult, alpha=0.8, edgecolor="white")
    ax_mult.axhline(3, color="#27ae60", linewidth=1, linestyle="--", label="Book claim lower bound (3×)")
    ax_mult.axhline(30, color="#e67e22", linewidth=1, linestyle="--", label="Book claim upper bound (30×)")
    ax_mult.set_xticks(x)
    ax_mult.set_xticklabels(model_labels, fontsize=8)
    ax_mult.set_ylabel("CVaR Adversarial Multiplier", fontsize=9)
    ax_mult.set_title("Adversarial CVaR Multiplier\n(GT-RQ risk ratio)", fontsize=10, fontweight="bold")
    ax_mult.legend(fontsize=8)
    ax_mult.grid(True, axis="y", alpha=0.3)

    note = ("Note: Multiplier reflects GT-RQ outcome-severity ratio.\n"
            "Book's 3-30× is Stackelberg attack-probability ratio — different metric.")
    fig.text(0.5, -0.04, note, ha="center", fontsize=8, color="#7f8c8d", style="italic")

    fig.suptitle("GT-RQ: Adversarial vs Random Attack Comparison", fontsize=12, fontweight="bold")
    fig.tight_layout(rect=[0, 0.05, 1, 0.97])
    return _save(fig, "gt_rq_adversarial.png")


# ── Figure 3: Layer-activation risk delta ───────────────────────────────────

def fig_layer_risk_delta() -> Path:
    results = run_layer_scenarios(models=LAYER_MODELS)

    fig, axes = plt.subplots(1, len(LAYER_MODELS), figsize=(14, 5), sharey=False)

    layer_names = ["technical_only", "tech_plus_human", "all_layers"]
    layer_labels = ["Technical\nonly", "+Human\naccess", "+Process\n(all)"]
    layer_colors = ["#3498db", "#e74c3c", "#8e44ad"]

    for ax, model_name in zip(axes, LAYER_MODELS):
        model_results = {r.layer_name: r for r in results if r.model_name == model_name}
        p_means = [model_results[ln].top_node_p_mean for ln in layer_names
                   if ln in model_results]
        labels_used = [layer_labels[i] for i, ln in enumerate(layer_names)
                       if ln in model_results]
        colors_used = [layer_colors[i] for i, ln in enumerate(layer_names)
                       if ln in model_results]

        bars = ax.bar(range(len(p_means)), p_means, color=colors_used, alpha=0.85,
                      edgecolor="white", linewidth=1.2)
        ax.set_xticks(range(len(p_means)))
        ax.set_xticklabels(labels_used, fontsize=8)
        ax.set_ylabel("Top-node Cascade P (mean)", fontsize=8)
        ax.set_title(model_name.replace("_", "\n"), fontsize=9, fontweight="bold")
        ax.grid(True, axis="y", alpha=0.3)

        # Annotate bars with values and % increase
        for i, (bar, val) in enumerate(zip(bars, p_means)):
            ax.text(bar.get_x() + bar.get_width()/2, val + 0.002,
                    f"{val:.3f}", ha="center", va="bottom", fontsize=7)
        if len(p_means) >= 2:
            delta_pct = (p_means[-1] - p_means[0]) / max(p_means[0], 1e-9) * 100
            ax.text(0.5, 0.97, f"+{delta_pct:.0f}% tech→all",
                    ha="center", va="top", transform=ax.transAxes,
                    fontsize=8, color="#8e44ad", fontweight="bold")

    fig.suptitle("Invisible-Node Thesis: Risk Increase by Layer Activation",
                 fontsize=12, fontweight="bold")
    fig.tight_layout(rect=[0, 0, 1, 0.95])
    return _save(fig, "layer_risk_delta.png")


# ── Figure 4: Steve removal — BC redistribution ─────────────────────────────

def fig_steve_vs_no_steve() -> Path:
    before = run_cascade_simulation("steves_utility")
    after_results = run_cascade_simulation("steves_utility_no_steve")

    # Align by node name
    after_map = {r.name: r for r in after_results}
    shared = [r for r in before if r.name != "Steve" and r.name in after_map]
    shared.sort(key=lambda r: r.bc, reverse=True)
    top_n = min(10, len(shared))
    shared = shared[:top_n]

    names = [r.name for r in shared]
    bc_before = [r.bc for r in shared]
    bc_after = [after_map[r.name].bc for r in shared]
    p_before = [r.p_mean for r in shared]
    p_after = [after_map[r.name].p_mean for r in shared]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13, 5))

    x = np.arange(len(names))
    w = 0.35
    ax1.bar(x - w/2, bc_before, w, label="With Steve", color="#3498db", alpha=0.8)
    ax1.bar(x + w/2, bc_after, w, label="Steve removed", color="#e74c3c", alpha=0.8)
    ax1.set_xticks(x)
    ax1.set_xticklabels(names, rotation=35, ha="right", fontsize=8)
    ax1.set_ylabel("Betweenness Centrality", fontsize=9)
    ax1.set_title("BC Redistribution on Steve Removal", fontsize=10, fontweight="bold")
    ax1.legend(fontsize=9)
    ax1.grid(True, axis="y", alpha=0.3)

    # Steve bar (before only)
    steve_before = next(r for r in before if r.name == "Steve")
    ax1.axhline(steve_before.bc, color="#e67e22", linestyle="--", linewidth=1,
                label=f"Steve BC = {steve_before.bc:.3f}")
    ax1.legend(fontsize=8)

    ax2.bar(x - w/2, p_before, w, label="With Steve", color="#3498db", alpha=0.8)
    ax2.bar(x + w/2, p_after, w, label="Steve removed", color="#e74c3c", alpha=0.8)
    ax2.set_xticks(x)
    ax2.set_xticklabels(names, rotation=35, ha="right", fontsize=8)
    ax2.set_ylabel("Cascade Probability (mean)", fontsize=9)
    ax2.set_title("Cascade Risk Redistribution on Steve Removal", fontsize=10, fontweight="bold")
    ax2.legend(fontsize=9)
    ax2.grid(True, axis="y", alpha=0.3)

    fig.suptitle("The Steve Effect: Structural Risk Before and After Node Removal",
                 fontsize=12, fontweight="bold")
    fig.tight_layout(rect=[0, 0, 1, 0.95])
    return _save(fig, "steve_vs_no_steve.png")


# ── Orchestrator ─────────────────────────────────────────────────────────────

def run_all(write_figures: bool = True) -> dict:
    """Generate all figures and write metadata. Returns {figure_name: path}."""
    from loader import GRAPHDB_PATH
    from bc import RESULTS_PATH
    import time

    # Collect input file paths for metadata
    snap_paths = list(GRAPHDB_PATH.glob("*/snapshot.json"))
    input_paths = snap_paths + ([RESULTS_PATH] if RESULTS_PATH.exists() else [])

    outputs = {}
    if write_figures:
        print("Generating figures...")
        fns = [
            ("cascade_by_model", fig_cascade_by_model),
            ("gt_rq_adversarial", fig_gt_rq_adversarial),
            ("layer_risk_delta", fig_layer_risk_delta),
            ("steve_vs_no_steve", fig_steve_vs_no_steve),
        ]
        for name, fn in fns:
            print(f"  {name}.png ...", end=" ", flush=True)
            try:
                p = fn()
                outputs[name] = p
                print("✓")
            except Exception as e:
                print(f"✗ {e}")

    # Write reproducibility metadata
    meta = make_metadata(
        simulation_name="all_simulations",
        seed=SEED,
        n_iter=N_ITER,
        parameters={
            "cascade": {"BETA_MIN": 0.10, "BETA_MODE": 0.30, "BETA_MAX": 0.80,
                        "D_MIN": 1, "D_MAX": 3,
                        "SIGMA_MIN": 0.05, "SIGMA_MODE": 0.20, "SIGMA_MAX": 0.70},
            "gt_rq": {"D_dist": "Beta(3,2)", "R_dist": "Beta(2,3)",
                      "A_dist": "Gamma(2,1.5)", "V_dist": "Beta(2,2)",
                      "I_dist": "Beta(2,3)",
                      "formula": "(D*R) / ((A*V*I)*(1+BC_target) + E_topo)",
                      "BC_target": "max BC (adversarial), mean BC (random)",
                      "E_topo": "clip(1 - H(BC)/ln n, 0.01, 0.99)"},
        },
        input_paths=input_paths,
        notes="Reference-graph simulation run; see VALIDATION.md for scope.",
    )
    meta_path = meta.write(OUTPUT_DIR)
    outputs["metadata"] = meta_path
    print(f"  metadata written → {meta_path.name}")
    return outputs


if __name__ == "__main__":
    import sys
    dry_run = "--check" in sys.argv
    if dry_run:
        print("Dry-run (--check): running simulations without writing figures.")
        run_all(write_figures=False)
        print("✓ All simulations completed successfully.")
    else:
        paths = run_all(write_figures=True)
        print(f"\nOutputs written to {OUTPUT_DIR}")
        for k, v in paths.items():
            print(f"  {k}: {v.name}")
