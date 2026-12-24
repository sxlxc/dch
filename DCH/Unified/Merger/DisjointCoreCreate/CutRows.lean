module
public import DCH.Unified.Merger.DisjointCoreCreate.CutLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate
namespace Cuts

variable {g f : Heap} {vs : List Loc} {cs : List Cut} {w : Word}

def linked (g : Heap) (cs : List Cut) (before : Word := .nil) : Prop :=
  match cs with
  | [] => True
  | c::xs => g.lookup c.addr = some (cutRow c before (front (xs.map Cut.addr))) ∧
      linked g xs (.ptr c.addr)

theorem build_links (sp : Spine 2 g w (cs.map Cut.addr)) (data : backs g cs) :
    linked g cs := by
  suffices ∀ xs ys : List Cut, cs = xs ++ ys → ∀ v, Spine 2 g v (ys.map Cut.addr) →
      linked g ys (optPtr (xs.map Cut.addr).getLast?) from this [] cs rfl w sp
  intro xs ys
  induction ys generalizing xs with
  | nil => exact fun _ _ _ => trivial
  | cons c ys ih =>
    intro e v path
    obtain ⟨_,r,lk,tail⟩ := path
    obtain ⟨z,eq⟩ := data _ _ _ e
    have row := Option.some.inj (lk.symm.trans eq)
    subst r
    have ptr : z = front (ys.map Cut.addr) := head_of tail
    refine ⟨by rw [← ptr];exact eq,?_⟩
    simpa only [List.map_append,List.map_singleton,List.getLast?_concat,optPtr] using
      ih (xs++[c]) (by simp [e]) _ tail

theorem linked.atIndex (l : linked g cs) (i : ℕ) (hi : i < cs.length) :
    g.lookup cs[i].addr = some (cutRow cs[i] (prev (cs.map Cut.addr) i) (next (cs.map Cut.addr) i)) := by
  suffices ∀ (p : Word), linked g cs p → g.lookup cs[i].addr = some
      (cutRow cs[i] (if i = 0 then p else prev (cs.map Cut.addr) i) (next (cs.map Cut.addr) i)) by
    cases i with
    | zero => exact this .nil l
    | succ j => exact this .nil l
  clear l
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    intro p h
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,List.map_cons,show next (c.addr::cs.map Cut.addr) 0 =
        front (cs.map Cut.addr) from by cases cs <;> rfl]
      exact h.1
    | succ j =>
      have rest := ih j (by simpa using hi) _ h.2
      cases j with
      | zero => exact rest
      | succ k =>
        cases cs with
        | nil => simp at hi
        | cons d ds => exact rest

theorem linked.move {p : Word} (l : linked g cs p)
    (keep : ∀ c ∈ cs, f.lookup c.addr = g.lookup c.addr) : linked f cs p := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih => exact ⟨(keep _ List.mem_cons_self).trans l.1,ih l.2 (fun _ m => keep _ (.tail _ m))⟩

theorem linked.chain {p : Word} (l : linked g cs p) (sub : HeapSub g f)
    (caches : ∀ c ∈ cs, TaggedPointRow f c.left.cache c.left.point ∧
      TaggedPointRow f c.right.cache c.right.point) :
    SymShortcutList f (front (cs.map Cut.addr)) (cs.map Cut.symbolic) (cs.map Cut.addr) := by
  induction cs generalizing p with
  | nil => exact ⟨rfl,trivial⟩
  | cons c cs ih =>
    obtain ⟨a,b⟩ := caches c List.mem_cons_self
    have eq : front (cs.map Cut.addr) = Arena.front (cs.map Cut.addr) .nil := by cases cs <;> rfl
    exact ⟨rfl,⟨_,c.left.cache,c.right.cache,sub _ _ l.1,rfl,rfl,eq,a,b⟩,
      (ih l.2 (fun _ h => caches _ (.tail _ h))).2⟩

theorem path_from {x : Data} {b : Bool} {xs : List Loc}
    (lane_ : Lane x g b) (eq : x.lane b = xs++vs) : path g vs := by
  induction vs generalizing xs with
  | nil => trivial
  | cons v vs ih =>
    have len : xs.length < (x.lane b).length := by simp [eq]
    have at_ : (x.lane b)[xs.length] = v := by simp [eq]
    have next_ : next ((x.lane b).map Loc.addr) xs.length = first vs := by
      simp only [eq,List.map_append,List.map_cons,next,List.getElem?_append_right
        (show (xs.map Loc.addr).length ≤ xs.length+1 by simp),List.length_map]
      cases vs <;> simp [first,front,optPtr]
    obtain ⟨_,_,ca,_,_,_,lk⟩ := lane_.cells xs.length len
    rw [at_] at ca lk
    exact ⟨⟨_,lk,next_,rfl⟩,(cache_compatible ca).2.1,ih (xs:=xs++[v]) (by simp [eq])⟩

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
