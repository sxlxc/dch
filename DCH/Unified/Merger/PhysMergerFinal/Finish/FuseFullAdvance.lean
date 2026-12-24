module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFullMark
import Mathlib.Tactic

/-! Visit the whole eligible interval, including marked end positions. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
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


def EndPoint (f : Heap) (z r : Loc) := if z.addr = r.addr then deep f z else f

private theorem deep_deep (f : Heap) (z : Loc) : deep (deep f z) z = deep f z := by
  cases e : f.lookup z.addr <;> simp [deep,updField,e,Function.update_idem]

def Apart (vs tail : List Loc) :=
  ∀ v ∈ vs, ∀ i, v.shortcut = some i → ∀ w ∈ tail, w.shortcut ≠ some i

private theorem append_sub {a b c d : List Loc} (ab : a ⊆ b) (cd : c ⊆ d) :
    a ++ c ⊆ b ++ d := fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp (fun e => ab e) (fun e => cd e))

theorem advance_full (fr : Frame x h root d past gone cs g)
    (lane : x.lane d = pre ++ l::((v::vs) ++ tail)) (off : Apart (v::vs) tail)
    (edge : Boundary l v) (inc : past ⊆ pre++[l]) :
    ∃ z init moved suffix f keep del,
      v::vs = moved ++ suffix ∧ moved ≠ [] ∧ moved.getLast? = some z ∧
      x.lane d = init ++ z::(suffix++tail) ∧
      (past++moved ⊆ init++[z]) ∧ (∀ a ys, suffix = a::ys → Boundary z a) ∧
      (visibleInside moved).length + del.length = 1 ∧ Motion g root d r l z f ∧
      Frame x h root d (past++moved) (gone++del) keep (EndPoint f z r) := by
  have pos : x.lane d = pre ++ l::v::(vs++tail) := lane
  obtain ⟨⟨_,rd,word⟩,fresh⟩ := entry fr pos edge inc
  cases tag : v.shortcut with
  | none =>
    have next : x.lane d = (pre++[l]) ++ v::(vs++tail) := by simp [pos]
    have mv : v ∈ x.lane d := by simp [pos]
    refine ⟨v,pre++[l],[v],vs,tint g v r,cs,[],rfl,by simp,rfl,next,append_sub inc
      (List.Subset.refl _),?_,by simp [visibleInside,tag],?_,by
      have same : EndPoint (tint g v r) v r = deep g v := by unfold EndPoint tint;split <;> rfl
      rw [same];simpa using fr.extend mv tag⟩
    · intro _ _ _ i _
      simp [tag]
    exact .edge v (fr.next pos) ⟨_,rd,by rw [word,tag];rfl⟩
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (fr.state.marks d v (by simp [pos]) i tag)
    obtain ⟨a,w,br,pin⟩ := fr.state.guards d c mc
    obtain ⟨rfl,mid,suffix,rest,body,after_,marks⟩ := split_full lane edge
      (off v List.mem_cons_self _ tag) tag br
    let moved := v::mid
    let z := moved.getLast (by simp [moved])
    have last : moved.getLast? = some z := List.getLast?_eq_some_getLast _
    have first : moved.head? = some v := rfl
    have all : ∀ q ∈ moved, q.shortcut = some c.addr := by
      intro q mq
      rcases List.mem_cons.mp mq with rfl | m
      · exact tag
      exact marks _ m
    have here := fr.pending mc (by simp [pos]) tag fresh
    obtain ⟨left,right,rfl⟩ := List.append_of_mem here
    have more : x.lane d = pre ++ l::(moved ++ w::rest) := by
      rw [lane,body];simp [moved,after_]
    have later := fr.splice more br all first last
    obtain ⟨ys,cut⟩ := List.getLast?_eq_some_iff.mp last
    have ne : moved ≠ [] := by simp [moved]
    have empty : visibleInside moved = [] :=
      List.filter_eq_nil_iff.mpr fun q mq => by simp [all _ mq]
    have span : v::vs = moved ++ suffix := by simp [body,moved]
    let init := (pre++[l])++ys
    refine ⟨z,init,moved,suffix,_,left++right,[c],span,ne,last,?_,?_,?_,by simp [empty],
      .jump w v z c _ _ (fr.next pos) ⟨_,rd,word.trans (by rw [tag];rfl)⟩
        (fr.jump more inc pin first last),?_⟩
    · rw [lane,span,cut];simp [init]
    · rw [cut]
      rw [show init ++ [z] = (pre++[l]) ++ (ys++[z]) from List.append_assoc _ _ _]
      exact append_sub inc (List.Subset.refl _)
    · intro q qs heq
      rw [heq,List.cons_append] at after_
      obtain rfl := (List.cons.inj after_).1
      intro i hit prev
      have same := all z (List.mem_of_getLast? last)
      rw [Option.some.inj (prev.symm.trans same)] at hit
      exact br.neRight hit
    unfold EndPoint
    split
    · rw [retired,deep_deep]
      exact later
    exact later

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
