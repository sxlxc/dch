module

public import DCH.Unified.Merger.MergerCharges.Cover
public import DCH.Unified.Merger.MergerReplace.Full


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open PointerMachine HeapFrame MergerBands
open Splitter (physSplitter)
open DCH.JoinDelete.Physical (Directory)

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

local notation "M" => 1 + List.length (Inputs.left I) + List.length (Inputs.right I) + List.length L

theorem report_space : (I.report J).length ≤ I.left.length + I.right.length + L.length := by
  exact (List.length_filter_le ..).trans ((SharedHandle.Creation.visible_length J).trans
    (PaperReplace.result_count I side p L))

theorem charges_space {A B : Finset Point}
    (left : Ledger.Charges I J L old new false A)
    (right : Ledger.Charges I J L old new true B) :
    A.card + B.card ≤ I.left.length + I.right.length := by
  have one {g D} (h : Ledger.Charges I J L old new g D) :
      D.card ≤ (I.side g).length := by
    have sub : D ⊆ (I.side g).toFinset := fun x m =>
      (Finset.mem_filter.mp (show x ∈ drops I J L old new g from mem_drops.mpr (h x m))).1
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  exact Nat.add_le_add (one left) (one right)

theorem window_space {A B : Finset Point} {k m : ℕ} {w : Renew.Window} {r : SearchResult}
    (left : Ledger.Charges I J L old new false A)
    (right : Ledger.Charges I J L old new true B)
    (cover : w.size + r.departures.length ≤ k * (N) + m * (A.card+B.card)) :
    w.size ≤ (2*k+m) * (M) := by
  have rep := report_space (I:=I) (side:=side) (p:=p) (L:=L)
  have card := charges_space left right
  rw [Nat.add_mul,Nat.mul_comm 2 k,Nat.mul_assoc k]
  exact (Nat.le_add_right ..).trans (cover.trans
    (Nat.add_le_add (Nat.mul_le_mul_left k (by omega)) (Nat.mul_le_mul_left m (by omega))))

def spaceRate (k m scratch : ℕ) :=
  MergerReplace.C + 2 + 2 + 4*(2*k+m) + Splitter.physSplitter.C + 2 + scratch

private theorem sum_space {n x y l a b c d e g z k m scratch : ℕ}
    (live : x ≤ k*n) (splice : a ≤ 2*n) (patch : b ≤ 2*n)
    (roof : c ≤ 4*(m*n)) (probe : d ≤ l*n) (report : e ≤ 2*n) (misc : g ≤ scratch*n)
    (peak : z ≤ x + a + b + c + d + e + g + y) :
    z ≤ (k+2+2+4*m+l+2+scratch)*n + y := by
  simp only [Nat.add_mul,Nat.mul_assoc 4] at *
  omega

/-- The scratch terms may coexist. The frame is included exactly once.
The input live bound comes directly from MergerRep and the window bound
is derived from charge support, independently of the initial credit. -/
theorem replace_space_bound {d : Directory} {dir phi : ℕ} {loc : LocatorTable}
    {owned : Rows 10} (frame : Rows 10) (rep : MergerRep d dir I loc phi owned)
    {A B : Finset Point} {k m : ℕ} {w : Renew.Window} {r : SearchResult}
    (left : Ledger.Charges I J L old new false A)
    (right : Ledger.Charges I J L old new true B)
    (cover : w.size + r.departures.length ≤ k * (N) + m * (A.card+B.card))
    {spliceRows patchRows roofRows probeRows reportRows other scratch peak part : ℕ}
    (splice : spliceRows ≤ 2*L.length) (patch : patchRows ≤ L.length+2)
    (roof : roofRows ≤ 4*w.size)
    (segment : part ≤ (J).left.length + (J).right.length)
    (probe : probeRows ≤ physSplitter.C*(1+part))
    (report : reportRows ≤ 2*(I.report J).length)
    (misc : other ≤ scratch * (M))
    (peak_le : peak ≤ owned.keys.card + spliceRows + patchRows + roofRows + probeRows +
      reportRows + other + frame.keys.card) :
    peak ≤ spaceRate k m scratch * (M) + frame.keys.card := by
  have v := window_space left right cover
  have size := PaperReplace.result_count I side p L
  have out := report_space (I:=I) (side:=side) (p:=p) (L:=L)
  exact sum_space (n:=M) (k:=MergerReplace.C) (l:=physSplitter.C) (m:=2*k+m)
    (rep.live_space.trans (Nat.mul_le_mul_left _ (by omega))) (by omega) (by omega)
    (roof.trans (Nat.mul_le_mul_left 4 v))
    (probe.trans (Nat.mul_le_mul_left _ (by omega))) (by omega) misc peak_le

/-- The maximum used by routine sequencing also covers a separately
priced prefix or a report emitted on the new owned heap. -/
theorem peak_max {a b frame C D n : ℕ} (x : a ≤ C*n + frame) (y : b ≤ D*n + frame) :
    max a b ≤ max C D * n + frame :=
  max_le (x.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left ..)) _))
    (y.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right ..)) _))

end DCH.Unified.Merger.MergerCharges
