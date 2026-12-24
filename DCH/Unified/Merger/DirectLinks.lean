module

public import DCH.Unified.Merger.DirectLinks.Create
public import DCH.Unified.Merger.DirectLinks.Locator
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

/-! Direct source access in the low 80 registers.

* `createRoutine_fresh` supplies the two open descriptors for the existing creator.
  `createDirectRoutine_runs` includes the three wiring passes and returns the report.
* `directSpliceRoutine_runs` stops at the local edit boundary. The retained case
  returns the unchanged representation. The changed case gives `LocalEdit.window`,
  the paired track, local fingers, neighbor writes and exact frame accounting.
* `reclaimDirectRoutine_runs` restores the saved fields and consumes the whole
  allocation of a `DirectLocatorInv`.
-/

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {s : State} {h f : Rows 10} {ads : List ℕ}

theorem DirectLocatorInv.locator_closed (rep : DirectLocatorInv d dir I loc phi h)
    (m : p ∈ I.visible) (j : Fin 10) (lo : 3 ≤ j.val) :
    Inside h (fieldAt h (loc.locate p) j) := by
  obtain ⟨_,_,_,_,o,_,_,_,_,_,pub,_⟩ := rep.layout
  obtain ⟨a,k,_,addr⟩ := pub p m
  rw [← addr]
  exact o.safe a k _ lo

theorem LocalEdit.anchors {packet : Word}
    (post : LocalEdit d dir I loc side p L h f packet s)
    (rep : DirectLocatorInv d dir I loc phi h) (exposed : p ∈ I.visible) :
    ∃ pre after, I.visible = pre ++ p :: after ∧
      s.reg 4 = Search.back (pre.map loc.locate) ∧ s.reg 5 = Search.front (after.map loc.locate) := by
  obtain ⟨l,r,eq,x,y⟩ := neighbors rep exposed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,prev,next,_⟩ := post.window
  exact ⟨l,r,eq,prev.trans x,next.trans y⟩

/-- In addition to the local hardware result, choose a valid public table
for the new visible set, including physical base witnesses for newly exposed points. -/
theorem directSplice_located_runs (rep : DirectLocatorInv d dir I loc phi h)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (edit : LegalReplace I side p L)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' f (s.reg 1) L ads) :
    ∃ t work, (directSpliceRoutine side).Runs s t work (s.size+3*L.length) ∧
      t.reg 9 = .ptr dir ∧ SpliceResult d' dir I loc phi side p L h f (s.reg 1) t ∧
      Located d' I (I.replace side p L) loc t.heap ∧
      (p ∈ L → work ≤ 11) ∧ work ≤ 241*(1+L.length) := by
  obtain ⟨t,work,run,root,post,bounds⟩ :=
    directSpliceRoutine_runs rep same edit heap sep stored top cur pkt
  exact ⟨t,work,run,root,post,post.located rep.legal edit stored,bounds⟩

/-- Use the creator's full register file while retaining the caller's high bank. -/
theorem directSplice_banked_runs {n : ℕ} {u : Store (regs+n) 10}
    (rep : DirectLocatorInv d dir I loc phi h)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (edit : LegalReplace I side p L)
    (heap : u.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset))
    (top : u.reg (Fin.castAdd n (9 : Fin regs)) = .ptr dir)
    (cur : u.reg (Fin.castAdd n (0 : Fin regs)) = .ptr (loc.locate p))
    (pkt : Packet10 d' f (u.reg (Fin.castAdd n (1 : Fin regs))) L ads) :
    ∃ t work, ((directSpliceRoutine side).bank n).Runs u t work (u.size+3*L.length) ∧
      t.reg (Fin.castAdd n (9 : Fin regs)) = .ptr dir ∧
      SpliceResult d' dir I loc phi side p L h f (u.reg (Fin.castAdd n (1 : Fin regs)))
        (t.base (R:=regs) (K:=n)) ∧ Located d' I (I.replace side p L) loc t.heap ∧
      (∀ i : Fin n, t.reg (Fin.natAdd regs i) = u.reg (Fin.natAdd regs i)) ∧
      (p ∈ L → work ≤ 11) ∧ work ≤ 241*(1+L.length) := by
  obtain ⟨v,k,run,root,post,table,fee⟩ := directSplice_located_runs
    (s:=u.base (R:=regs) (K:=n)) rep same edit heap sep stored top cur pkt
  have lift := (directSpliceRoutine side).bank_runs (u.extra (R:=regs) (K:=n)) run
  rw [Store.extend_base] at lift
  have low (i : Fin regs) : (v.extend (u.extra (R:=regs) (K:=n))).reg (Fin.castAdd n i) =
      v.reg i := by simp [Store.extend]
  exact ⟨_,k,lift,(low 9).trans root,by rw [Store.base_extend];exact post,table,
    fun i => by simp [Store.extend,Store.extra],fee⟩

/-- The incoming source slot and the forward links still describe the packet
after the predecessor, twin and hull updates have all finished. -/
theorem LocalEdit.source {packet : Word} (post : LocalEdit d dir I loc side p L h f packet s) :
    ∃ cs root i r, cs.map Cell.point = L ∧ Based d cs ∧ (cs.map Cell.addr).Nodup ∧
      s.reg 21 = prev root i ∧ s.heap.lookup i = some r ∧
      r (slot side root i) = Splice.first cs (s.reg 22) ∧
      Splice.Linked s.heap (s.reg 22) cs := by
  obtain ⟨_,_,_,cs,_,_,_,_,a,_,⟨o,e,_⟩,_⟩ := post
  obtain ⟨root,i,r,_,pr,l,x⟩ := a.incoming
  obtain ⟨v,k,y⟩ := e.low _ _ l
  refine ⟨cs,root,i,v,a.pts,a.based,a.nd,o.prevNode.trans pr,k,?_,?_⟩
  · rw [o.nextNode,y _ (by unfold slot;split <;> cases side <;> decide),x]
  rw [o.nextNode]
  exact e.links a.links

theorem Back.last_back (xs : List ℕ) : Back.last .nil xs = Search.back xs := by
  suffices ∀ w, Back.last w xs = Arena.front xs.reverse w from this .nil
  induction xs with
  | nil => intro; rfl
  | cons i xs ih =>
    intro w
    rw [Back.last,ih,List.reverse_cons]
    cases xs.reverse <;> rfl

theorem reclaimDirect_banked_runs {n : ℕ} {u : Store (regs+n) 10}
    (rep : DirectLocatorInv d dir I loc phi h)
    (heap : u.heap = h ∪ f) (sep : h.Disjoint f)
    (top : u.reg (Fin.castAdd n (9 : Fin regs)) = .ptr dir) :
    ∃ t work, (reclaimDirectRoutine.bank n).Runs u t work u.size ∧ t.heap = f ∧
      work ≤ (C+32)*(1+h.keys.card) := by
  obtain ⟨v,k,run,out,fee⟩ := reclaimDirectRoutine_runs
    (s:=u.base (R:=regs) (K:=n)) rep heap sep top
  have lift := reclaimDirectRoutine.bank_runs (u.extra (R:=regs) (K:=n)) run
  rw [Store.extend_base] at lift
  exact ⟨_,k,lift,out,fee⟩

end DCH.Unified.Merger.DirectLinks
