import CapsetPaper.PartII.Maj.Main
import CapsetPaper.Metric.Proof.CAT0Comparison
import TomarGraph

/-!
# The geometric part of Tomar's Conjecture 10.3
The only hypothesis on a metric space is CAT(0). There is no supplied majorant.
-/
open CapsetPaper CapsetPaper.Geom
noncomputable section
namespace OddCycle.Tomar
universe u
variable {m : ℕ} {Y : Type u} [MetricSpace Y]

theorem cat0_witness (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y) :
    ∃ k, Transport.witness m k ∈ probVec (Fin (2*m+1)) ∧
      edgeSum (cycleCompl (2*m+1)) (fun i j => dist (x i) (x j)) ≤ Lm m *
        (2 * ∑ i, ∑ j, Transport.witness m k i * Transport.witness m k j * dist (x i) (x j)) := by
  obtain ⟨p,hp,hs,hd⟩ := PartII.Maj.polygon_majorization Y hY (2*m) x
  rw [edgeSum_complement (by omega) _ (fun _ _ => dist_comm _ _) (fun _ => dist_self _)]
  exact majorized_witness hm _ (fun _ _ => dist_comm _ _) (fun _ => dist_self _) ⟨p,hp,hs,hd⟩

theorem cat0_odd_complement (hm : 2 ≤ m) (hY : IsCAT0 Y) (x : Fin (2*m+1) → Y) :
    edgeSum (cycleCompl (2*m+1)) (fun i j => dist (x i) (x j)) ≤
      Lm m * Cq (fun i j => dist (x i) (x j)) := by
  obtain ⟨p,hp,hs,hd⟩ := PartII.Maj.polygon_majorization Y hY (2*m) x
  exact metric_transfer hm x p hp hs hd

theorem comparison_odd_complement (hm : 2 ≤ m) (hY : IsCAT0Comparison Y)
    (x : Fin (2*m+1) → Y) :
    edgeSum (cycleCompl (2*m+1)) (fun i j => dist (x i) (x j)) ≤
      Lm m * Cq (fun i j => dist (x i) (x j)) :=
  cat0_odd_complement hm ((CAT0_iff_comparison_proof Y).mpr hY) x

#print axioms PartII.Maj.polygon_majorization
#print axioms CAT0_iff_comparison_proof
#print axioms cat0_witness
#print axioms cat0_odd_complement
#print axioms comparison_odd_complement
end OddCycle.Tomar
