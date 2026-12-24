module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekEnds
import Mathlib.Tactic

/-! Locate a stable interval of eligible vertices from two physical marker descriptors. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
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


variable {ll rr : Option Loc}

theorem packed_slot {i : ℕ} {j : Fin 10} {w : Word} (p : Compressed x h g)
    (ne : j ≠ 7) (r : Slot h i j w) : Slot g i j w := by
  obtain ⟨_,rd,val⟩ := r
  exact ⟨_,p.read rd,(compress_other ne).trans val⟩

theorem packed_point {i : ℕ} {p : TaggedPoint} (mask : Compressed x h g)
    (r : TaggedPointRow h i p) : TaggedPointRow g i p := by
  obtain ⟨_,rd,a,b,c⟩ := r
  exact ⟨_,mask.read rd,(compress_other (by decide)).trans a,
    (compress_other (by decide)).trans b,(compress_other (by decide)).trans c⟩

theorem cached (a : State x root h) (mask : Compressed x h g)
    (m : v ∈ x.lane d) : Cached g v := by
  obtain ⟨_,_,eq⟩ := List.append_of_mem m
  obtain ⟨_,rd,ptr,_⟩ := line a eq
  exact ⟨packed_slot mask (by decide) ⟨_,rd,ptr⟩,packed_point mask (cache a m).2⟩

open MergerInit.Machine (Run)

theorem locate (a : State x root h) (mask : Compressed x h s.heap)
    (left : Found s.heap true i (token ll)) (right : Found s.heap false j (token rr))
    (p : s.reg 0 = .ptr j) (q : s.reg 1 = .ptr i)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    {P : ∀ τ, Opening x I d τ → Prop}
    (ans : ∀ᶠ τ in levels, ∃ m : Opening x I d τ,
      P τ m ∧
      Answer true τ ((I τ).side d).toFinset (x.family τ d) m.lo.1 (x.lane d) ll ∧
      Answer false τ ((I τ).side d).toFinset (x.family τ d) m.hi.1 (x.lane d) rr) :
    ∃ t pre vs tail, Run begin_ s t (predClock polyCmpX + 130) s.size ∧ t.heap = s.heap ∧
      x.lane d = pre ++ vs ++ tail ∧ Separate vs pre ∧ Separate vs tail ∧
      t.reg 0 = front (vs.map Loc.addr) ∧ t.reg 1 = optPtr (vs.map Loc.addr).getLast? ∧
      t.reg 2 = s.reg 2 ∧ ∀ᶠ τ in levels, ∃ m : Opening x I d τ,
        P τ m ∧ m.eligible (protectedCuts m) = vs.map (Loc.eval τ) := by
  let us := selection ll rr (x.lane d)
  have done : ∀ᶠ τ in levels, ∃ pre tail, x.lane d = pre ++ us ++ tail ∧
      ∃ m : Opening x I d τ, P τ m ∧ m.eligible (protectedCuts m) = us.map (Loc.eval τ) := by
    filter_upwards [geo,ans,comparisons (x.lane d)] with τ info resolved order
    obtain ⟨m,ok,w,e⟩ := resolved
    obtain ⟨z,us',a,strip,ex⟩ := info.2.split info.1 m
    rw [show us = us' from selected w e order strip]
    exact ⟨z,a,strip.span,m,ok,ex⟩
  obtain ⟨τ,⟨m,_,w,e⟩,⟨legal,track⟩,compar,pre,tail,span,_⟩ :=
    (ans.and (geo.and ((comparisons (x.lane d)).and done))).exists
  have eligible : ∀ᶠ τ in levels, ∃ m : Opening x I d τ, P τ m ∧
      m.eligible (protectedCuts m) = us.map (Loc.eval τ) := by
    filter_upwards [done] with τ h
    exact h.choose_spec.choose_spec.2
  have sep := separate a geo span (eligible.mono fun _ h => ⟨_,h.choose_spec.2⟩)
  obtain ⟨t,go,hp,l,r,k⟩ := begin_runs left right p q
    (fun _ m => cached a mask (w.present _ m)) (fun _ m => cached a mask (e.present _ m))
  have chain := upperChain_increasing ((I τ).side d).toFinset
  rw [←legal.side_canonical,←track.source,List.pairwise_map] at chain
  have regs := endpoints w.present e.present compar chain
  exact ⟨t,pre,us,tail,go,hp,span,sep.1,sep.2,l.trans regs.1.symm,r.trans regs.2.symm,k,eligible⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
