module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTransition
import Mathlib.Tactic

/-! One step consumes a single clear vertex or all vertices of the next mark. -/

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


private theorem append_sub {a b c d : List Loc} (ab : a ⊆ b) (cd : c ⊆ d) :
    a ++ c ⊆ b ++ d := fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp (fun e => ab e) (fun e => cd e))

private theorem tail_of_split {a : Loc} {mid vs rest : List Loc}
    (eq : vs ++ [r] = mid ++ a::rest) :
    ∃ suffix, vs = mid ++ suffix ∧ suffix ++ [r] = a::rest := by
  have size := congrArg List.length eq
  simp only [List.length_append,List.length_cons,List.length_nil] at size
  have bound : mid.length ≤ vs.length := by omega
  have front : vs.take mid.length = mid := by
    rw [←List.take_append_of_le_length bound (l₂:=[r]),eq,List.take_left]
  refine ⟨vs.drop mid.length,(List.take_append_drop mid.length vs).symm.trans (congrArg (· ++ vs.drop mid.length) front),?_⟩
  rw [←List.drop_append_of_le_length bound,eq,List.drop_left]

theorem advance_mark (fr : Frame x h root d past gone cs g)
    (lane : x.lane d = pre ++ l::((v::vs) ++ r::tail)) (east : r.shortcut = none)
    (edge : Boundary l v) (inc : past ⊆ pre++[l]) :
    ∃ z init moved suffix f keep del,
      v::vs = moved ++ suffix ∧ moved ≠ [] ∧
      x.lane d = init ++ z::(suffix++r::tail) ∧
      (past++moved ⊆ init++[z]) ∧ Boundary z ((suffix++[r]).headD r) ∧
      (visibleInside moved).length + del.length = 1 ∧ Motion g root d r l z f ∧
      Frame x h root d (past++moved) (gone++del) keep f := by
  have pos : x.lane d = pre ++ l::v::(vs++r::tail) := lane
  obtain ⟨⟨_,rd,word⟩,fresh⟩ := entry fr pos edge inc
  cases tag : v.shortcut with
  | none =>
    have next : x.lane d = (pre++[l]) ++ v::(vs++r::tail) := by simp [pos]
    have neq := ends_ne fr.state next
    have mv : v ∈ x.lane d := by simp [pos]
    refine ⟨v,pre++[l],[v],vs,deep g v,cs,[],rfl,by simp,next,append_sub inc
      (List.Subset.refl _),?_,by simp [visibleInside,tag],?_,by simpa using fr.extend mv tag⟩
    · intro i _
      simp [tag]
    have raw : Motion g root d r l v (tint g v r) :=
      .edge v (fr.next pos) ⟨_,rd,by rw [word,tag];rfl⟩
    rwa [tint,ite_eq_right neq] at raw
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (fr.state.marks d v (by simp [pos]) i tag)
    obtain ⟨a,w,br,pin⟩ := fr.state.guards d c mc
    have full : x.lane d = pre ++ l::(v::(vs++[r]) ++ tail) := by simp [pos]
    obtain ⟨rfl,mid,rest,eq,marks⟩ := split_marked full edge east
      (by change ((v::vs)++[r]).getLast? = some r;rw [List.getLast?_concat]) tag br
    obtain ⟨suffix,body,after_⟩ := tail_of_split eq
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
    have more : x.lane d = pre ++ l::(moved ++ w::(rest ++ tail)) := by
      rw [full,eq];simp [moved]
    have later := fr.splice more br all first last
    obtain ⟨ys,cut⟩ := List.getLast?_eq_some_iff.mp last
    have ne : moved ≠ [] := by simp [moved]
    have empty : visibleInside moved = [] :=
      List.filter_eq_nil_iff.mpr fun q mq => by simp [all _ mq]
    have span : v::vs = moved ++ suffix := by simp [body,moved]
    let init := (pre++[l])++ys
    refine ⟨z,init,moved,suffix,_,_,[c],span,ne,?_,?_,?_,by simp [empty],?_,later⟩
    · rw [lane,span,cut];simp [init]
    · rw [cut]
      rw [show init ++ [z] = (pre++[l]) ++ (ys++[z]) from List.append_assoc _ _ _]
      exact append_sub inc (List.Subset.refl _)
    · rw [after_]
      change Boundary z w
      intro i hit prev
      have same := all z (List.mem_of_getLast? last)
      rw [Option.some.inj (prev.symm.trans same)] at hit
      exact br.neRight hit
    exact .jump w v z c _ _ (fr.next pos) ⟨_,rd,word.trans (by rw [tag];rfl)⟩
      (fr.jump more inc pin first last)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
