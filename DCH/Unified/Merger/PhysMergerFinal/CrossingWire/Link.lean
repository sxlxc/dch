module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Allocate
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical
theorem appendLink_exec {s : WireStore} {head tail item : Fin 24} {f : Fin 10}
    {last : Option ℕ} (cur : s.reg tail = optPtr last) (nul : s.reg 8 = .nil)
    (live : ∀ a ∈ last, a ∈ s.heap) (ne : item ≠ head) :
    (appendLink head tail item f).exec s = some
      ⟨((if last.isNone then s.put head (s.reg item) else s).put tail (s.reg item)).reg,
        updField s.heap last f (s.reg item)⟩ := by
  cases last with
  | none => simp [appendLink,Step.exec,cur,nul,optPtr,Store.put,ne]
  | some a =>
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (live a rfl)
    simp [appendLink,Step.exec,cur,nul,optPtr,lk,updField,Store.put]
def appendResult (s : WireStore) (head tail : Fin 24) (f : Fin 10) (last : Option ℕ)
    (item : Word) : WireStore :=
  ⟨((if last.isNone then s.put head item else s).put tail item).reg,
    updField s.heap last f item⟩
def publish (s : WireStore) (e : Event) (q : Edges) (lastSite lastBox : Option ℕ) : WireStore :=
  let v := allocated s e q
  let a := appendResult v (siteHeadReg q.source.side) (siteTailReg q.source.side) 1 lastSite
    (.ptr (s.heap.keys.sup Nat.succ+4))
  let b : WireStore := ⟨a.reg,updField a.heap (some e.query.sep) 5 (.ptr (s.heap.keys.sup Nat.succ+4))⟩
  let c := appendResult b 1 2 6 lastBox (.ptr e.query.sep)
  c.put 0 (e.row 3)
theorem wireStep_exec {s : WireStore} {e : Event} {q : Edges} {lastSite lastBox : Option ℕ}
    (a : q.Ready s.heap e) (cur : s.reg 0 = .ptr e.slot) (nul : s.reg 8 = .nil)
    (event : s.heap.lookup e.slot = some e.row) (sep : e.row 2 = .ptr e.query.sep)
    (divider : s.heap.lookup e.query.sep = some q.divider)
    (sTail : s.reg (siteTailReg q.source.side) = optPtr lastSite)
    (bTail : s.reg 2 = optPtr lastBox)
    (sLive : ∀ i ∈ lastSite, i ∈ s.heap) (bLive : ∀ i ∈ lastBox, i ∈ s.heap)
    (sOff : e.slot ∉ lastSite ∧ e.query.sep ∉ lastSite) (bOff : e.slot ∉ lastBox)
    (ne : e.slot ≠ e.query.sep) :
    wireStep.exec s = some (publish s e q lastSite lastBox) := by
  let v := allocated s e q
  let site := s.heap.keys.sup Nat.succ+4
  let u := appendResult v (siteHeadReg q.source.side) (siteTailReg q.source.side) 1 lastSite (.ptr site)
  let w : WireStore := ⟨u.reg,updField u.heap (some e.query.sep) 5 (.ptr site)⟩
  let k := appendResult w 1 2 6 lastBox (.ptr e.query.sep)
  have read := readEdges_exec a cur event sep divider
  have alloc := allocateSite_exec a
  have old {i : ℕ} (m : i ∈ s.heap) : v.heap.lookup i = s.heap.lookup i := by
    have lt := Finset.le_sup (f := Nat.succ) (Finmap.mem_keys.mpr m)
    change i+1 ≤ s.heap.keys.sup Nat.succ at lt
    apply lookup_insertRows
    simp only [Edges.rows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have keep (h g : Heap) (eq : h.keys = g.keys) {i} (m : i ∈ g) : i ∈ h :=
    Finmap.mem_keys.mp (eq.symm ▸ Finmap.mem_keys.mpr m)
  have pub := appendLink_exec (s:=v) (head:=siteHeadReg q.source.side) (tail:=siteTailReg q.source.side) (item:=19) (f:=1)
    (by cases b : q.source.side <;> simpa [v,allocated,edgeRegs,Store.put,siteTailReg,b] using sTail)
    (by simpa [v,allocated,edgeRegs,Store.put] using nul)
    (fun i hi => Finmap.mem_iff.mpr (by rw [old (sLive i hi)]; exact Finmap.mem_iff.mp (sLive i hi)))
    (by cases q.source.side <;> decide)
  have div : u.heap.lookup e.query.sep = some q.divider :=
    (updField_lookup_ne _ _ (fun eq => sOff.2 (by rw [eq]; rfl))).trans
      ((old (Finmap.mem_of_lookup_eq_some divider)).trans divider)
  have link := appendLink_exec (s:=w) (head:=1) (tail:=2) (item:=7) (f:=6)
    (by cases b : q.source.side <;> cases lastSite <;>
        simpa [w,u,appendResult,v,allocated,edgeRegs,Store.put,siteTailReg,siteHeadReg,b] using bTail)
    (by cases b : q.source.side <;> cases lastSite <;>
        simpa [w,u,appendResult,v,allocated,edgeRegs,Store.put,siteTailReg,siteHeadReg,b] using nul)
    (fun i hi => keep _ _ (updField_keys ..) (keep _ _ (updField_keys ..)
      (Finmap.mem_iff.mpr (by rw [old (bLive i hi)]; exact Finmap.mem_iff.mp (bLive i hi)))))
    (by decide)
  have ev : k.heap.lookup e.slot = some e.row :=
    (updField_lookup_ne _ _ (fun eq => bOff (by rw [eq]; rfl))).trans
      ((updField_lookup_ne _ _ (fun eq => ne (Option.some.inj eq).symm)).trans
        ((updField_lookup_ne _ _ (fun eq => sOff.1 (by rw [eq]; rfl))).trans
          ((old (Finmap.mem_of_lookup_eq_some event)).trans event)))
  have v7 : v.reg 7 = .ptr e.query.sep := by simp [v,allocated,edgeRegs,Store.put]
  have v19 : v.reg 19 = .ptr site := by simp [v,allocated,edgeRegs,Store.put,site]
  have v17 : v.reg 17 = bit q.source.side := by simp [v,allocated,edgeRegs,Store.put]
  have v21 : v.reg 21 = .scalar 0 := by simp [v,allocated,edgeRegs,Store.put]
  rw [v19] at pub
  change (appendLink _ _ _ _).exec v = some u at pub
  have u7 : u.reg 7 = .ptr e.query.sep := by
    cases b : q.source.side <;> cases lastSite <;> simp [u,appendResult,siteHeadReg,siteTailReg,b,Store.put,v7]
  have u19 : u.reg 19 = .ptr site := by
    cases b : q.source.side <;> cases lastSite <;> simp [u,appendResult,siteHeadReg,siteTailReg,b,Store.put,v19]
  have w7 : w.reg 7 = .ptr e.query.sep := u7
  rw [w7] at link
  change (appendLink _ _ _ _).exec w = some k at link
  have k0 : k.reg 0 = .ptr e.slot := by
    cases b : q.source.side <;> cases lastSite <;> cases lastBox <;>
      simp [k,w,u,v,appendResult,siteHeadReg,siteTailReg,b,allocated,edgeRegs,Store.put,cur]
  have write : (Step.write 7 5 19 : WireStep).exec u = some w := by
    simp [Step.exec,u7,u19,div,w,updField]
  have last : (Step.read 0 3 0 : WireStep).exec k = some (k.put 0 (e.row 3)) := by
    simp [Step.exec,k0,ev]
  change (readEdges.exec s >>= fun y => allocateSite.exec y >>= fun z =>
    (Step.ifEq 17 21 (finish false) (finish true)).exec z) = some (k.put 0 (e.row 3))
  rw [read]
  change (allocateSite.exec (edgeRegs s e q) >>= fun z =>
    (Step.ifEq 17 21 (finish false) (finish true)).exec z) = _
  rw [alloc]
  change (Step.ifEq 17 21 (finish false) (finish true)).exec v = _
  cases b : q.source.side <;> simp [Step.exec,finish,Step.seqList,v17,v21,bit,b,siteHeadReg,siteTailReg] at pub ⊢
  all_goals
    rw [pub]
    change ((Step.write 7 5 19 : WireStep).exec u >>= fun x =>
      (appendLink 1 2 7 6).exec x >>= fun y => (Step.read 0 3 0 : WireStep).exec y) = _
    rw [write]
    change ((appendLink 1 2 7 6).exec w >>= fun y => (Step.read 0 3 0 : WireStep).exec y) = _
    rw [link]; exact last
end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
