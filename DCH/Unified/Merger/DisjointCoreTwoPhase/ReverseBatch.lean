module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Orphan
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandFold
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "B" => SiteBand S T H
local notation "E" => EdgeEquality S T H

def cutBands (xs : List (ℝ × ℝ)) : List B :=
  xs.map fun p => .reversed (.cut p.1) (.cut p.2)

def jobOf (result : Option (E × E × BandJob)) := result.map fun p => p.2.2

/-- Physical representation of one iteration, including all the rows
drained by the nested loop. Lists are in stack order. -/
inductive ReverseBatch : Heap → Word → List B → Heap → Word → Option (E × E × BandJob) → Prop
  | cuts {h d g z p w a b} (part : Split h d g) (rows : Cuts d z p w) :
      ReverseBatch h (.ptr z.addr) [.reversed (.cut a) (.cut b)] g w none
  | orphan {h g w e b j cut} (part : Split h (orphanHeap j cut w) g) (data : Orphan j cut w) :
      ReverseBatch h (.ptr j.addr) [.reversed (.equality e) (.cut b)] g w none
  | flush {h v g w a e} {xs : List (ℝ × ℝ)} (rows : Streak h v xs.length g w none) :
      ReverseBatch h v (.reversed (.cut a) (.equality e) :: cutBands xs) g w none
  | whole {g w j e f} (fresh : j.addr ∉ g) (diff : j.addr ≠ j.lo.addr) :
      ReverseBatch (g.insert j.addr (j.raw w)) (.ptr j.addr) [.reversed (.equality e) (.equality f)]
        g w (some (e,f,j))
  | join {h v g w a b e f j} {xs : List (ℝ × ℝ)} (rows : Streak h v xs.length g w (some j)) :
      ReverseBatch h v (.reversed (.cut a) (.equality f) :: cutBands xs ++
        [.reversed (.equality e) (.cut b)]) g w (some (e,f,j))

variable {s : State} {h d g : Heap} {v w : Word} {bs : List (SiteBand S T H)} {out : Option (EdgeEquality S T H × EdgeEquality S T H × BandJob)}

theorem ReverseBatch.run (rows : ReverseBatch h v bs g w out) (eq : s.heap = h)
    (cur : saved s (arg 3) = v) (zero : saved s (arg 9) = .nil) :
    v ≠ .nil ∧ ∃ t, packBody.Runs s t (384*bs.length) s.size ∧
      t.heap = packedHeap g w (saved s (cell 25)) (jobOf out) ∧ saved t (arg 3) = w ∧
      saved t (cell 25) = packedHead (saved s (cell 25)) (jobOf out) ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 25 → i ≠ pendingEq → saved t i = saved s i := by
  cases rows with
  | cuts part rows =>
    obtain ⟨t,go,hp,_,ptr,bank⟩ := discard_runs cur zero (eq.symm ▸ part) rows
    exact ⟨by simp,t,go.mono (by simp) le_rfl,hp,ptr,bank _ (by decide),fun i a _ _ => bank i a⟩
  | orphan part data =>
    obtain ⟨t,go,hp,ptr,bank⟩ := data.run cur zero (eq.symm ▸ part)
    exact ⟨by simp,t,go,hp,ptr,bank _ (by decide),fun i a _ _ => bank i a⟩
  | whole fresh diff =>
    obtain ⟨t,go,hp,ptr,head,bank⟩ := pack_band cur zero (w:=w) (by rw [eq];exact Finmap.lookup_insert _) diff
    rw [eq,Finmap.insert_insert] at hp
    exact ⟨by simp,t,go.mono (by simp) le_rfl,hp,ptr,head,fun i a b _ => bank i a b⟩
  | flush rows | join rows =>
    obtain ⟨t,go,hp,ptr,head,_,bank⟩ := rows.run eq cur zero
    refine ⟨by cases rows;simp,t,go.mono ?_ le_rfl,hp,ptr,head,bank⟩
    simp only [cutBands,List.length_cons,List.length_append,List.length_map,List.length_nil]
    omega

theorem ReverseBatch.frame (rows : ReverseBatch h v bs g w out) (sep : h.Disjoint d) :
    ReverseBatch (h ∪ d) v bs (g ∪ d) w out ∧ g.Disjoint d := by
  cases rows with
  | cuts part data =>
    obtain ⟨hp,dis⟩ := split_more part sep
    exact ⟨.cuts hp data,dis⟩
  | orphan part data =>
    obtain ⟨hp,dis⟩ := split_more part sep
    exact ⟨.orphan hp data,dis⟩
  | @whole g w j e f fresh diff =>
    have off := sep j.addr (Finmap.mem_insert.mpr (.inl rfl))
    rw [← Finmap.insert_union]
    exact ⟨.whole (by simp [fresh,off]) diff,fun i m => sep i (Finmap.mem_insert.mpr (.inr m))⟩
  | flush rows =>
    obtain ⟨more,dis⟩ := rows.frame sep
    exact ⟨.flush more,dis⟩
  | join rows =>
    obtain ⟨more,dis⟩ := rows.frame sep
    exact ⟨.join more,dis⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
