module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Feed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def choose (i : Fin R) (yes no : Prog24) := Routine.branch (.equal i rNull) yes no

theorem choose_yes {i : Fin R} {p : Prog24} (q : Prog24) {s t : Store24} {k peak : ℕ}
    (eq : s.reg i = s.reg rNull) (run : p.Runs s t k peak) :
    (choose i p q).Runs s t (k+1) (max s.size peak) :=
  Routine.branch_runs (P := p) (Q := q) (b := true) (by simp [Comparison.target, eq]) run

theorem choose_no {i : Fin R} (p : Prog24) {q : Prog24} {s t : Store24} {k peak : ℕ}
    (ne : s.reg i ≠ s.reg rNull) (run : q.Runs s t k peak) :
    (choose i p q).Runs s t (k+1) (max s.size peak) :=
  Routine.branch_runs (P := p) (Q := q) (b := false) (by simp [Comparison.target, ne]) run

def finishRoutine : Prog24 :=
  Routine.seq rGuard (headStep.toRoutine rGuard) (choose rRoot prependRoutine feedRoutine)

def finishCost (n : ℕ) := headStep.cost + 3 + prependCost + feedStep.cost + carryCost n

theorem finishRoutine_runs {s : Store24} {a b c f : Rows} {xs ys : List Item}
    {p q root host : ℕ} {m : Item}
    (left : Model (s.reg rRoot) xs p a) (right : Tree24Model root ys q b)
    (kc : c.keys = {m.addr}) (ic : ItemStored c host m)
    (hh : s.heap = a ∪ (c ∪ (b ∪ f))) (da : a.Disjoint (c ∪ (b ∪ f)))
    (dc : c.Disjoint (b ∪ f)) (db : b.Disjoint f)
    (gm : s.reg rItem = .ptr m.addr) (gr : s.reg rKey = .ptr root)
    (gy : s.reg rPay = optPtr (ys.map Item.addr).head?) (gn : s.reg rNull = .nil)
    (gx : xs ≠ [] → s.reg reg21 = optPtr (xs.map Item.addr).getLast?)
    (sort : List.Pairwise (· < ·) ((xs ++ m :: ys).map Item.key)) :
    ∃ t z root' phi work,
      finishRoutine.Runs s t work (max s.size (t.size + 1)) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ t.reg rRoot = .ptr root' ∧
      Tree24Model root' (xs ++ m :: ys) phi z ∧
      work + K_split * phi ≤ K_split * (p + q) +
        finishCost (Nat.log 2 (min xs.length ys.length + 1)) := by
  obtain ⟨H, r, rfl, rfl, nr, _, kb, ns, dl, lv, rfl⟩ := right
  have cab := (Finmap.disjoint_union_right ..).mp dc
  rw [← Finmap.union_assoc] at da
  obtain ⟨dacb, daf⟩ := (Finmap.disjoint_union_right ..).mp da
  have df : (c ∪ b).Disjoint (a ∪ f) := (Finmap.disjoint_union_right ..).mpr
    ⟨Finmap.Disjoint.symm _ _ dacb, (Finmap.disjoint_union_left ..).mpr ⟨cab.2, db⟩⟩
  obtain ⟨d, g, ex, head, dd, kd, keep⟩ :=
    headStep_exec nr kb ns dl lv kc ic cab.1 df gm gy
  obtain ⟨dda, ddf⟩ := (Finmap.disjoint_union_right ..).mp dd
  have he : s = ⟨s.reg, (c ∪ b) ∪ (a ∪ f)⟩ := by
    rw [← Finmap.union_assoc, Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ dacb), Finmap.union_assoc,
      Finmap.union_assoc, ← hh]
  have step : headStep.exec s = some ⟨g, (a ∪ d) ∪ f⟩ := by
    rw [Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ dda), Finmap.union_assoc]
    exact (congrArg headStep.exec he).trans ex
  have run := (headStep.sound rGuard step).1
  have az : headStep.allocs = 0 := rfl
  rw [az, Nat.add_zero] at run
  have sz : (a ∪ d ∪ f).keys.card = s.size := by
    rw [Store.size, hh]; simp only [Finmap.keys_union, kd, Finset.union_assoc]
  have io : Handles r m g := ⟨(keep _ (by decide)).trans gm, (keep _ (by decide)).trans gr,
    (keep _ (by decide)).trans gy, (keep _ (by decide)).trans gn⟩
  have root := keep rRoot (by decide)
  rcases left with ⟨hr, rfl, rfl, rfl⟩ | ⟨p', hr, hm⟩
  · rw [Finmap.empty_union] at run sz
    obtain ⟨t, z, rt, phi, k, tail, ht, dz, reg, model, hw⟩ := prependRoutine_runs head ddf io sort
    have br := choose_yes (i := rRoot) feedRoutine (root.trans (hr.trans io.gn.symm)) tail
    have full := Routine.seq_runs rGuard run br
    refine ⟨t, z, rt, phi, _, full.mono le_rfl ?_, ht, dz, reg, model, ?_⟩
    · simp only [Store.size] at sz ⊢
      omega
    · rw [Nat.zero_add]; unfold finishCost; omega
  · have d' := Finmap.Disjoint.symm _ _ dda
    obtain ⟨t, z, rt, phi, k, tail, ht, dz, reg, model, hw⟩ :=
      feedRoutine_runs hm head d' ((Finmap.disjoint_union_left ..).mpr ⟨daf, ddf⟩) io
        ((keep _ (by decide)).trans (gx hm.nonempty)) (root.trans hr) sort
    have ne : g rRoot ≠ g rNull := by rw [root, hr, io.gn]; simp
    have br := choose_no (i := rRoot) prependRoutine ne tail
    have full := Routine.seq_runs rGuard run br
    refine ⟨t, z, rt, phi, _, full.mono le_rfl ?_, ht, dz, reg, model, ?_⟩
    · simp only [Store.size] at sz ⊢
      omega
    · unfold finishCost; omega
