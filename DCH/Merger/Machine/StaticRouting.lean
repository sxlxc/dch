module

public import DCH.Merger.Machine.SourceOwnership
import Mathlib.Tactic

/-! From public creation packets to usable bridge routing for disjoint
sources. The three follow-up calls take the original packet heads and
the first locator returned by the visible-union call. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.StaticRouting
open Set PointerMachine FingerTree.Code FingerTree.Code.Flow SourceRows
open scoped Classical

def load (h : Storage) (w : Word) : Memory := ⟨Function.update (fun _ => .nil) 0 w,h⟩
def first (ids : List ℕ) := (ids.head?.map Word.ptr).getD .nil

theorem create_routing (I : Inputs) (legal : I.Legal) (dis : Disjoint I.left.toFinset I.right.toFinset)
    (reuse : Point → Option ℕ) :
    let P := StaticCreate.program
    let a := P.marshal P.blank I.left
    let b := P.marshalUsing a.state reuse I.right
    let initial := P.start b.state P.createLabel a.head b.head
    (∀ p ∈ I.right, ∀ i, reuse p=some i → (p,i) ∈ a.bases) →
    ∃ res : CallResult P.machine.State, ∃ l r z : Memory,
      ∃ leftCall : (machine (SourceRows.blocks false)).Call (SourceRows.At false 0 (load res.state.heap a.head)) (SourceRows.At false 2 l),
      ∃ rightCall : (machine (SourceRows.blocks true)).Call (SourceRows.At true 0 (load l.heap b.head)) (SourceRows.At true 2 r),
      ∃ bridgeCall : (machine BridgeTable.blocks).Call (BridgeTable.At 0 (load r.heap (first res.output))) (BridgeTable.At 6 z),
      P.evaluates initial res ∧
      res.time+leftCall.time+rightCall.time+bridgeCall.time ≤ 89*(I.left.length+I.right.length)+27 ∧
      res.peak ≤ 3*(I.left.length+I.right.length) ∧
      max leftCall.space (max rightCall.space bridgeCall.space) ≤ 2*(I.left.length+I.right.length) ∧
      z.heap.keys=res.state.heap.keys ∧ z.heap.keys.card ≤ 2*(I.left.length+I.right.length) ∧
      ∃ R : Publish.Routing I z.heap, R.source=chooseSide I ∧ res.output=I.visible.map R.loc ∧
        (∃ vs : List Cell, Chain z.heap 5 vs ∧ Chain z.heap 7 vs.reverse ∧ vs.map Cell.point=I.visible ∧
          ∀ q ∈ vs, R.loc q.point=q.addr) ∧
        (∀ p ∈ I.visible, ∃ i, FingerTree.Code.read z.heap (R.loc p) 0=some (.ptr i) ∧
          ((p,i) ∈ a.bases ∨ (p,i) ∈ b.bases) ∧
          FingerTree.Code.read z.heap i 0=some (.scalar p.1) ∧ FingerTree.Code.read z.heap i 1=some (.scalar p.2)) := by
  dsimp only
  intro allowed
  let P := StaticCreate.program
  let a := P.marshal P.blank I.left
  let b := P.marshalUsing a.state reuse I.right
  obtain ⟨res,A,B,vs,eval,out,vis,_,owners,_,_,ha,hb,sub,pa,pb,nd,ca,cb,cv,back,time,peak,size⟩ :=
    StaticCreate.create_visible I legal reuse allowed
  have nn := points_unique legal dis pa pb
  let loc := address (A++B)
  have atq (q : Cell) (mem : q ∈ vs) : loc q.point=q.addr := address_eq nn (sub mem)
  have ra := SourceRows.walk false A .nil (load res.state.heap a.head) ca
    (by simpa [load] using ha.symm) (by simp [load,Function.update]) (by simp [load,Function.update])
  obtain ⟨l,runA,fA,ma⟩ := ra
  obtain ⟨cl,tA,sA⟩ := runA.call (halt (SourceRows.blocks false) (b:=2) rfl rfl l)
  have ca' := fA.chain (by decide) cv
  obtain ⟨r,runB,fB,mb⟩ := SourceRows.walk true B .nil (load l.heap b.head) (fA.chain (by decide) cb)
    (by simpa [load] using hb.symm) (by simp [load,Function.update]) (by simp [load,Function.update])
  obtain ⟨cr,tB,sB⟩ := runB.call (halt (SourceRows.blocks true) (b:=2) rfl rfl r)
  have apart : (A.map Cell.addr).Disjoint (B.map Cell.addr) := by
    rw [MergeMachine.Unique,List.map_append,List.nodup_append] at nd
    exact fun _ ha hb => nd.2.2 _ ha _ hb rfl
  have ma' := fB.rows apart _ ma
  have cv' := fB.chain (by decide) ca'
  have prepared := prepare legal dis pa pb ma' mb cv' sub vis
  have rep : res.output=I.visible.map loc := by
    rw [out,←vis,List.map_map]
    apply List.map_congr_left
    exact fun q h => (atq q h).symm
  have first_eq : first res.output=BridgeTable.head loc (I.visible.map (SourceTag.ofPoint I)) := by
    rw [rep]
    simp [first,BridgeTable.head,Publish.encode,List.head?_map,Option.map_map]
    rfl
  obtain ⟨z,cz,tc,sc,kz,fr,R,rl,rs⟩ := BridgeTable.initialize_bridge_fields I loc (load r.heap (first res.output)) prepared
    (by simpa [load] using first_eq) (by simp [load,Function.update]) (by simp [load,Function.update]) (by simp [load,Function.update])
  have la : A.length=I.left.length := by simpa using congrArg List.length pa
  have lb : B.length=I.right.length := by simpa using congrArg List.length pb
  have lv : I.visible.length ≤ I.left.length+I.right.length := by
    have exactSub : (I.visible.toFinset) ⊆ I.points := fun _ h => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h))
    have cap := Finset.card_le_card exactSub
    have nd : I.visible.Nodup := (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
    rw [List.toFinset_card_of_nodup nd] at cap
    exact cap.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  have kA : l.heap.keys=res.state.heap.keys := fA.keys
  have kB : r.heap.keys=l.heap.keys := fB.keys
  have spA : cl.space ≤ res.state.heap.keys.card := sA
  have spB : cr.space ≤ l.heap.keys.card := sB
  have spC : cz.space ≤ r.heap.keys.card := sc
  rw [kB,kA] at spC
  rw [kA] at spB
  refine ⟨res,l,r,z,cl,cr,cz,eval,by omega,peak,max_le (spA.trans size) (max_le (spB.trans size) (spC.trans size)),
    kz.trans (kB.trans kA),by rw [show z.heap.keys=res.state.heap.keys from kz.trans (kB.trans kA)]; exact size,R,rs,rl ▸ rep,?_⟩
  have save : Preserves r.heap z.heap 2 := ⟨kz.symm,fun a f ne => fr a f (.inr ne)⟩
  refine ⟨⟨vs,save.chain (by decide) (by decide) (by decide) cv',
    save.chain (by decide) (by decide) (by decide) (fB.chain (by decide) (fA.chain (by decide) back)),vis,rl ▸ atq⟩,?_⟩
  intro p hp
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp (vis ▸ hp : p ∈ vs.map Cell.point)
  obtain ⟨⟨sh,lk,base⟩,⟨row,rd,px,py⟩⟩ := StaticCreate.row_of_mem cv' mem
  refine ⟨q.base,?_,owners q mem,?_,?_⟩
  · rw [rl,atq _ mem,fr _ _ (.inr (by decide))]
    simp [load,FingerTree.Code.read,lk,base]
  · rw [fr _ _ (.inr (by decide))]
    simp [load,FingerTree.Code.read,rd,px]
  · rw [fr _ _ (.inr (by decide))]
    simp [load,FingerTree.Code.read,rd,py]

end DCH.Merger.Physical.StaticRouting
