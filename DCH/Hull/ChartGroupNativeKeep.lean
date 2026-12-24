module

public import DCH.Hull.ChartGroupNativeScratch
import Mathlib.Tactic

/-! No queue row can be a point base, a shell on a rooted chain or
a counted root. Removing every queue cell preserves the entire
two-way thread, the same ordered points and the same handles. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

open Arena (clearedRows)
variable {ids : List ℕ} {c : Merger.Physical.Cell}
  {cs : List Merger.Physical.Cell} {S : Finset Point}

theorem Scratch.base (q : Scratch H ids) (ok : Merger.Physical.Base H c) :
    c.base∉ids := by
  obtain ⟨row,rd,hx,_⟩ := ok
  intro bad
  rcases inside q.chain bad rd with nil_|⟨j,_,ptr⟩
  · rw [hx] at nil_;contradiction
  · rw [hx] at ptr;contradiction

theorem Scratch.chain_keep (q : Scratch H ids) (ok : Merger.Physical.Chain H 1 cs) :
    Merger.Physical.Chain (clearedRows H ids) 1 cs ∧ ∀ i∈cs.map Merger.Physical.Cell.addr,i∉ids := by
  induction cs with
  | nil => exact ⟨trivial,by simp⟩
  | cons p cs ih =>
    obtain ⟨row,rd,base,link,point,rest⟩ := ok
    obtain ⟨path,miss⟩ := ih rest
    have old := q.base point
    have sep : p.addr∉ids := by
      intro bad
      rcases inside q.chain bad rd with nil_|⟨j,hj,ptr⟩
      · rw [base] at nil_;contradiction
      · exact old ((Word.ptr.inj (ptr.symm.trans base)) ▸ hj)
    refine ⟨⟨row,?_,base,link,?_,path⟩,?_⟩
    · rw [Arena.clearedRows_lookup,ite_eq_right sep,rd]
    · obtain ⟨v,hit,data⟩ := point
      exact ⟨v,by rw [Arena.clearedRows_lookup,ite_eq_right old,hit],data⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · exact sep
      · exact miss _ mem

theorem Scratch.vertical (q : Scratch H ids) :
    Slot.Primary.Above id H (clearedRows H ids) := by
  have point {b x} (rd : FingerTree.Code.read H b 0=some (.scalar x)) : b∉ids := by
    obtain ⟨v,hit,hx⟩ := Option.map_eq_some_iff.mp rd
    intro bad
    rcases inside q.chain bad hit with nil_|⟨j,_,ptr⟩
    · rw [hx] at nil_;contradiction
    · rw [hx] at ptr;contradiction
  have keep {j f w} (off : j∉ids) (rd : FingerTree.Code.read H j f=some w) :
      FingerTree.Code.read (clearedRows H ids) j f=some w := by
    rw [FingerTree.Code.read,Arena.clearedRows_lookup,ite_eq_right off];exact rd
  refine ⟨fun _ _ rd => keep (point rd) rd,?_,?_,?_⟩
  · intro b _ i slot _ w rd
    obtain ⟨_,base⟩ := slot.baseRow
    obtain ⟨_,hit,ptr⟩ := Option.map_eq_some_iff.mp slot.payload
    rw [Slot.Primary.adjusted_id]
    apply keep _ rd
    intro bad
    rcases inside q.chain bad hit with nil_|⟨j,hj,link⟩
    · rw [ptr] at nil_;contradiction
    · exact point base ((Word.ptr.inj (link.symm.trans ptr)) ▸ hj)
  · intro node top _ w rd
    obtain ⟨_,count⟩ := top.count
    obtain ⟨_,hit,num⟩ := Option.map_eq_some_iff.mp count
    rw [Slot.Primary.adjusted_id]
    exact keep (fun h => q.plain _ h _ hit _ num) rd
  · intro i b x ptr base _ back
    have off : i∉ids := by
      intro bad
      obtain ⟨row,hit,link⟩ := Option.map_eq_some_iff.mp ptr
      rcases inside q.chain bad hit with nil_|⟨j,hj,tag⟩
      · rw [link] at nil_;contradiction
      · exact point base ((Word.ptr.inj (tag.symm.trans link)) ▸ hj)
    exact ⟨keep off ptr,keep off back⟩

def afterRelease (q : Scratch H ids) (r : Root d H S w) :
    Root d (clearedRows H ids) S w := by
  obtain ⟨path,skip⟩ := q.chain_keep r.thread.cells
  have live : r.node∉ids := by
    have num := r.count
    unfold FingerTree.Code.read at num
    obtain ⟨row,hit,count⟩ := Option.map_eq_some_iff.mp num
    exact fun h => q.plain _ h _ hit _ count
  have kept (i) (hi : i∈r.node::r.cells.map Merger.Physical.Cell.addr) (f : Fin 9) :
      FingerTree.Code.read (clearedRows H ids) i f=FingerTree.Code.read H i f := by
    have safe : i∉ids := (List.mem_cons.mp hi).elim (fun eq => eq.symm ▸ live) (skip i)
    rw [FingerTree.Code.read,FingerTree.Code.read,Arena.clearedRows_lookup,ite_eq_right safe]
  exact ⟨r.node,r.cells,r.handle,
    ⟨r.thread.forward.copy (fun _ hi => kept _ hi _),
      r.thread.backward.copy (fun _ hi => kept _ (by simpa using hi) _),r.thread.unique,path⟩,
    ⟨path,r.hull.points,r.hull.handles⟩,(kept _ (.head _) _).trans r.count,q.vertical.paths r.vertical⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
