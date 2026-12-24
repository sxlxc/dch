module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDeck
import Mathlib.Tactic

/-! A single physical replacement call. Every required tip is exposed by the
marker test itself. Both the logical and compressed representations are returned. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem ReadyRun.tips (elig : ReadyRun x I d l r vs) (a : State x root h)
    (geo : Geometry x I) (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ []) :
    l.shortcut = none ∧ r.shortcut = none := by
  have free (v : Loc) (tip : v = l ∨ v = r) : v.shortcut = none := by
    have mv : v ∈ x.lane d := by simp [lane,span];tauto
    cases mark : v.shortcut with
    | none => rfl
    | some i =>
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (a.marks d v mv i mark)
      obtain ⟨p,q,br,_⟩ := a.guards d c mc
      obtain ⟨τ,⟨_,run⟩,⟨legal,lanes⟩,facts,gap,matched⟩ :=
        (br.run.and (geo.lanes.and (geo.facts.and elig))).exists
      obtain ⟨w,old,_,_,ext⟩ := chord_geometry mc br (geo.chords d) (facts d) legal (lanes d)
      have mid := (run v mv).mp mark
      obtain ⟨k,guard,lo,hi⟩ := matched.guard nonempty
      have chosen : v.eval τ ∈ gap.eligible (protectedCuts gap) := by
        rw [matched];simp;rcases tip with rfl | rfl <;> simp
      have small : w.extent (upperClosure ((I τ).side d).toFinset) ⊆ gap.slab := by
        by_contra outside
        apply of_decide_eq_true (List.mem_filter.mp chosen).2 w
          (Finset.mem_filter.mpr ⟨old,outside⟩)
        rw [ext];exact ⟨mid.1.le,mid.2.le⟩
      obtain ⟨E,same,off⟩ := protect gap
      have spec := guardedCut_spec gap E off
      dsimp only at spec
      rw [same,guard] at spec
      have bound (y) (my : y ∈ x.lane d) (cover : (y.eval τ).1 ∈ w.extent
          (upperClosure ((I τ).side d).toFinset)) :
          (y.eval τ).1 ∈ Set.Icc (l.eval τ).1 (r.eval τ).1 := by
        have vert : y.eval τ ∈ upperVertices ((I τ).side d).toFinset := by
          rw [←mem_upperChain,←legal.side_canonical,←lanes];exact List.mem_map_of_mem my
        rw [←lo,←hi]
        exact spec.1.bounds _ (revealed old (facts d).apart small vert cover)
      have le := (mid.1.trans mid.2).le
      exfalso
      rcases tip with rfl|rfl
      · exact mid.1.not_ge (bound _ br.left (by rw [ext];exact ⟨le_rfl,le⟩)).1
      exact mid.2.not_ge (bound _ br.right (by rw [ext];exact ⟨le,le_rfl⟩)).2
  exact ⟨free _ (.inl rfl),free _ (.inr rfl)⟩

structure Reusable (x : Data) (I : Params → Inputs) (root : ℕ) (h g : Heap) : Prop where
  state : State x root h
  geometry : Geometry x I
  links : ∀ b, Links h root b (x.cuts b)
  compressed : Compressed x h g

theorem replace_run (a : Reusable x I root h s.heap)
    (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ [])
    (elig : ReadyRun x I d l r vs)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c gone cs k m, (replace d).Runs s t (39 * (visibleInside vs).length + 113) (s.size+3) ∧
      Model x h root d l r vs gone cs k c m ∧
      Reusable (result x d cs c vs) I root m t.heap ∧
      (∀ᶠ τ in levels, ∀ gap : Opening x I d τ, matchesRun gap τ l r vs →
        ∃ w, Renewal x d cs c vs τ gap w) ∧
      t.reg 9 = .ptr c.addr ∧ t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨west,east⟩ := elig.tips a.state a.geometry lane nonempty
  have order : x.lane d = pre ++ l::(vs ++ r::tail) := by simp [lane,span]
  obtain ⟨_,_,_,_,_,_,run,m,mask,regs⟩ :=
    logical_runs a.state a.geometry (a.links d) a.compressed order west east nonempty lo hi tag
  exact ⟨_,_,_,_,_,_,run,m,⟨m.state a.state lane nonempty,
    m.geometry a.state a.geometry lane west east nonempty elig,
    m.links a.state lane nonempty a.links,mask⟩,
    m.renew a.state a.geometry lane west east nonempty,regs⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
