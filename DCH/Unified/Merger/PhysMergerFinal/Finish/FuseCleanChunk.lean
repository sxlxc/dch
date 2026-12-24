module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleanMeter
import Mathlib.Tactic

/-! Single pin reset suffices for a whole discarded run. -/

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



theorem clean_chunk (st : State x root h) (link : Links h root d (x.cuts d))
    (mask : Compressed x h g) (ok : Allowed x h)
    (lane : x.lane d = pre ++ (v::vs) ++ tail)
    (west : Separate (v::vs) pre) (east : Separate (v::vs) tail) :
    ∃ z mid xs, v::vs = (v::mid) ++ xs ∧ (v::mid).getLast? = some z ∧
      Separate xs (v::mid) ∧ score (v::vs) = score xs+1 ∧ Drift g v z ∧
      rinse g (v::mid) = updField g (some v.cache) 8 .nil := by
  have fr := Frame.init st link mask
  have pos : x.lane d = pre ++ v::(vs++tail) := by simp [lane]
  have mv : v ∈ x.lane d := by simp [pos]
  obtain ⟨row,read,_,_,_,color⟩ := line st pos
  cases tag : v.shortcut with
  | none =>
    have free : ¬Deep x v.addr := by
      intro deep_
      obtain ⟨_,_,_,_,_,_,no,_⟩ := triples st mv deep_
      exact no tag
    have lk := (fr.exposed mv free (by simp)).trans read
    refine ⟨v,[],vs,rfl,rfl,?_,?_,.bare ⟨_,lk,by rw [color,tag]; rfl⟩,rfl⟩
    · simp [Separate,tag]
    simp [score,visibleInside,owners,tag];omega
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (st.marks d v mv i tag)
    obtain ⟨a,w,br,pin⟩ := st.guards d c mc
    have nz := prev_marked st pos tag
    obtain ⟨left,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast nz)
    let l := pre.getLast nz
    have edge : Boundary l v := fun j tag' => west v List.mem_cons_self _ tag' _ (List.getLast_mem nz)
    have front : x.lane d = left ++ l::v::(vs++tail) := by
      change x.lane d = left ++ (pre.getLast nz)::v::(vs++tail)
      exact pos.trans (by simpa using congrArg (· ++ v::(vs++tail)) eq)
    have lk := (fr.exposed mv (first_clear st front edge) (by simp)).trans read

    obtain ⟨same,mid,suffix,rest,body,after_,marks⟩ := split_full front edge
      (east v List.mem_cons_self _ tag) tag br
    subst a
    let moved := v::mid
    let z := moved.getLast (by simp [moved])
    have last : moved.getLast? = some z := List.getLast?_eq_some_getLast _
    have all : ∀ q ∈ moved, q.shortcut = some c.addr := by
      intro q mq
      rcases List.mem_cons.mp mq with rfl|m
      · exact tag
      exact marks _ m
    have here : x.lane d = left ++ l::(moved ++ w::rest) := by
      rw [front,body];simp [moved,after_]
    have beyond : ∀ u ∈ suffix, u.shortcut ≠ some c.addr := by
      intro q mq
      exact after_guard br (pre:=left++l::moved) (tail:=rest)
        (by simp [here]) q (by rw [← after_]; simp [mq])
    obtain ⟨pin',cache',last'⟩ := fr.land here (by simp) (fr.deck.pins c mc _ _ pin) last
    have span : v::vs = moved ++ suffix := by simp [moved,body]
    refine ⟨z,mid,suffix,span,last,?_,by rw [span];exact marked_drop all beyond,
      .jump _ _ _ ⟨_,lk,by rw [color,tag];rfl⟩ pin' cache' last',?_⟩
    · intro q mq j eq' p mp e
      exact beyond q mq (eq'.trans (e.symm.trans (all _ mp)))
    exact rinse_block st (ok.packed mask) (pre:=left++[l]) (tail:=w::rest) (d:=d) (by simp [here,moved]) all

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
