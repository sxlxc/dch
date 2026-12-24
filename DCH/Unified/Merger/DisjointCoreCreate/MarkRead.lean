module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkPattern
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

namespace Mark

def frontCut (cs : List Cut) := front (cs.map Cut.addr)

def path (h : Heap) : List Loc → Prop
  | [] => True
  | v::vs => (∃ r, h.lookup v.addr = some r ∧ r 1 = first vs ∧ r 2 = .ptr v.cache) ∧ path h vs

def track (h : Heap) : List Cut → Prop
  | [] => True
  | c::cs => (∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.left.cache ∧
      r 1 = .ptr c.right.cache ∧ r 2 = frontCut cs) ∧ track h cs

def stamp (h : Heap) (v : Loc) (c : Cut) := updField h (some v.addr) 7 (.ptr c.addr)

def applyWrites (h : Heap) : Writes → Heap
  | [] => h
  | (v,c)::ws => applyWrites (stamp h v c) ws

open SymbolicCreate

structure Tags (h : Heap) (vs : List Loc) (cs : List Cut) : Prop where
  lane : ∀ v ∈ vs, TaggedPointRow h v.cache v.point
  cuts : ∀ c ∈ cs, TaggedPointRow h c.left.cache c.left.point ∧
    TaggedPointRow h c.right.cache c.right.point

structure At (s : Mem) (flag : Bool) (vs : List Loc) (cs : List Cut) : Prop where
  tags : Tags s.heap vs cs
  src : path s.heap vs
  rows : track s.heap cs
  head : s.reg 0 = first vs
  cut : s.reg 1 = frontCut cs
  state : s.reg 2 = if flag then s.reg 1 else .nil
  nil : s.reg 3 = .nil

variable {h : Heap} {v : Loc} {c : Cut} {vs : List Loc} {cs : List Cut}

theorem edit {r : Row} {i : ℕ} (lk : h.lookup i = some r) :
    ∃ q, (stamp h v c).lookup i = some q ∧ ∀ j : Fin 10, j.val < 3 → q j = r j := by
  by_cases e : i = v.addr
  · subst i
    refine ⟨_,updField_lookup_self _ _ lk,?_⟩
    intro j lt
    exact Function.update_of_ne (show j ≠ 7 by intro e;subst j;contradiction) ..
  exact ⟨_,(updField_lookup_ne _ _ (by simpa using Ne.symm e)).trans lk,fun _ _ => rfl⟩

theorem Tags.move {g : Heap} (a : Tags h vs cs)
    (keep : ∀ {i r}, h.lookup i = some r →
      ∃ q, g.lookup i = some q ∧ ∀ j : Fin 10, j.val < 3 → q j = r j) :
    Tags g vs cs := by
  have move {i p} (row : TaggedPointRow h i p) : TaggedPointRow g i p := by
    obtain ⟨_,lk,x,y,z⟩ := row
    obtain ⟨_,rd,e⟩ := keep lk
    exact ⟨_,rd,(e 0 (by decide)).trans x,(e 1 (by decide)).trans y,(e 2 (by decide)).trans z⟩
  exact ⟨fun _ m => move (a.lane _ m),fun _ m => ⟨move (a.cuts _ m).1,move (a.cuts _ m).2⟩⟩

theorem Tags.tail (a : Tags h (v::vs) cs) : Tags h vs cs :=
  ⟨fun _ m => a.lane _ (.tail _ m),a.cuts⟩

theorem Tags.drop (a : Tags h vs (c::cs)) : Tags h vs cs :=
  ⟨a.lane,fun _ m => a.cuts _ (.tail _ m)⟩

theorem Tags.src (a : Tags h vs cs) (p : path h vs) : Cuts.path h vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨p.1,a.lane _ List.mem_cons_self,ih a.tail p.2⟩

theorem path_edit (a : path h vs) : path (stamp h v c) vs := by
  induction vs with
  | nil => trivial
  | cons u vs ih =>
    obtain ⟨⟨r,lk,n,p⟩,tail⟩ := a
    obtain ⟨q,rd,k⟩ := edit (v:=v) (c:=c) lk
    exact ⟨⟨q,rd,(k 1 (by decide)).trans n,(k 2 (by decide)).trans p⟩,ih tail⟩

theorem track_edit (a : track h cs) : track (stamp h v c) cs := by
  induction cs with
  | nil => trivial
  | cons u cs ih =>
    obtain ⟨⟨r,lk,l,n,p⟩,tail⟩ := a
    obtain ⟨q,rd,k⟩ := edit (v:=v) (c:=c) lk
    exact ⟨⟨q,rd,(k 0 (by decide)).trans l,(k 1 (by decide)).trans n,
      (k 2 (by decide)).trans p⟩,ih tail⟩

theorem path_of (a : Cuts.path h vs) : path h vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨a.1,ih a.2.2⟩

theorem track_of {p : Word} (a : Cuts.linked h cs p) : track h cs := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih => exact ⟨⟨_,a.1,rfl,rfl,rfl⟩,ih a.2⟩

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
