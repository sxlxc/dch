module

public import DCH.Merger.Machine.PartnerStream
import Mathlib.Tactic

/-! Materialize each tagged crossing in a fresh bounded-size record.
Only the fresh key and the preceding event head are needed at each cons.
Equal stored event values may occupy distinct records. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.EventPacket
open Overlay EventLinks PointerMachine FingerTree.Code
open scoped Classical

structure Packet where
  heap : Storage
  events : List (ℕ × Tagged)
  head : Word

def slots (rev : Bool) (rows : List (ℕ × Tagged)) : List Incidence.Cell :=
  rows.map (fun z => (z.1,coord rev z.2.point.1))

def fresh (h : Storage) : ℕ := (⟨fun _ => .nil,h⟩ : Memory).fresh

theorem absent (h : Storage) : fresh h ∉ h.keys := (⟨fun _ => .nil,h⟩ : Memory).fresh_absent

def row (x : ℝ) (next : Word) : Fin 9 → Word :=
  Function.update (Function.update (fun _ => .nil) 0 (.scalar x)) 1 next

def pack (rev : Bool) (h : Storage) : List Tagged → Packet
  | [] => ⟨h,[],.nil⟩
  | z::zs =>
    let tail := pack rev h zs
    let i := fresh tail.heap
    ⟨tail.heap.insert i (row (coord rev z.point.1) tail.head),(i,z)::tail.events,.ptr i⟩

structure Correct (h : Storage) (rev : Bool) (zs : List Tagged) (p : Packet) : Prop where
  old : Extends h p.heap
  size : p.heap.keys.card=h.keys.card+zs.length
  items : p.events.map Prod.snd=zs
  distinct : (p.events.map Prod.fst).Nodup
  live : ∀ i ∈ p.events.map Prod.fst, i ∈ p.heap.keys
  privateRows : ∀ i ∈ p.events.map Prod.fst, i ∉ h.keys
  first : p.head=Incidence.head (slots rev p.events)
  chain : Incidence.Stream p.heap (slots rev p.events)

theorem old_stream {a b : Storage} (ext : Extends a b) {xs : List Incidence.Cell}
    (chain : Incidence.Stream a xs) : Incidence.Stream b xs := by
  induction xs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨r,lk,k⟩ := fetch chain.1
    have keep := ext _ _ lk
    exact ⟨by simp [FingerTree.Code.read,keep,k],by simpa [FingerTree.Code.read,keep] using
      (show r 1=Incidence.head zs by simpa [FingerTree.Code.read,lk] using chain.2.1),ih chain.2.2⟩

theorem correct (rev : Bool) (h : Storage) (zs : List Tagged) : Correct h rev zs (pack rev h zs) := by
  induction zs with
  | nil => exact ⟨.refl h,by simp [pack],rfl,.nil,by simp [pack],by simp [pack],rfl,trivial⟩
  | cons z zs ih =>
    let p := pack rev h zs
    let i := fresh p.heap
    let r := row (coord rev z.point.1) p.head
    have free : i ∉ p.heap.keys := absent _
    have kept := Extends.insert p.heap i r free
    have added : (p.heap.insert i r).keys=insert i p.heap.keys := insertKeys _ _ _
    have newId : i ∉ p.events.map Prod.fst := fun m => free (ih.live _ m)
    have oldId : i ∉ h.keys := fun m => free (ih.old.keys m)
    change Correct h rev (z::zs) ⟨p.heap.insert i r,(i,z)::p.events,.ptr i⟩
    refine ⟨ih.old.trans kept,?_,by simpa only [List.map_cons,List.cons.injEq,true_and] using ih.items,
      List.nodup_cons.mpr ⟨newId,ih.distinct⟩,?_,?_,rfl,?_⟩
    · rw [added,Finset.card_insert_of_notMem free,show p.heap.keys.card=_ from ih.size,List.length_cons,Nat.add_assoc]
    · intro a ha
      rw [added]
      exact (List.mem_cons.mp ha).elim (fun e => Finset.mem_insert.mpr (.inl e))
        (fun m => Finset.mem_insert_of_mem (ih.live _ m))
    · intro a ha
      exact (List.mem_cons.mp ha).elim (fun e => e ▸ oldId) (ih.privateRows a)
    · refine ⟨?_,?_,old_stream kept ih.chain⟩
      · simp [FingerTree.Code.read,r,row,Function.update]
      · simpa [FingerTree.Code.read,r,row,Function.update,slots] using (show p.head=Incidence.head (slots rev p.events) from ih.first)

theorem extends_after {h k n : Storage} {es : List Incidence.Cell} (initial : Extends h k)
    (apart : ∀ i ∈ es.map Prod.fst, i ∉ h.keys) (frame : Incidence.Frame k n es) : Extends h n := by
  intro i r lk
  have old := initial _ _ lk
  have no : i ∉ es.map Prod.fst := fun mem => apart _ mem (Finmap.mem_of_lookup_eq_some lk)
  have each (f : Fin 9) : FingerTree.Code.read n i f=some (r f) := by
    rw [frame _ _ (.inl no)]
    simp [FingerTree.Code.read,old]
  obtain ⟨r',look,_⟩ := fetch (each 0)
  have eq : r'=r := funext fun f => by simpa [FingerTree.Code.read,look] using each f
  exact eq ▸ look

end DCH.Merger.Physical.EventPacket
