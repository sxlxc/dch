module

public import DCH.Merger.Machine.NativePartners
public import DCH.Merger.EventUnique
import Mathlib.Tactic

/-! A public creation packet supplies the actual owners, mixed-edge
routing table, and both physical directed-equality tables. Logical event
generation is costed separately from the six finite machine calls. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open Set Overlay EventLinks PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

def extendRouting {h k : Storage} {I : Inputs} (ext : Extends h k) (R : Publish.Routing I h) : Publish.Routing I k where
  loc := R.loc
  source := R.source
  injective := R.injective
  source_ok := R.source_ok
  rows p hp := by
    obtain ⟨r,prev,bridge,lk,left,valid,edge,re⟩ := R.rows p hp
    exact ⟨r,prev,bridge,ext _ _ lk,left,valid,edge,re⟩

structure CreationTables (I : Inputs) (h : Storage) (report : List ℕ) where
  routing : Publish.Routing I h
  emitted : report=I.visible.map routing.loc
  source : routing.source=chooseSide I
  incoming : List (ℕ × Tagged)
  outgoing : List (ℕ × Tagged)
  leftOrder : incoming.map Prod.snd=EventLinks.direction I.left I.right true
  rightOrder : outgoing.map Prod.snd=EventLinks.direction I.left I.right false
  forwardStream : Incidence.Stream h (EventPacket.slots false outgoing)
  backwardStream : Incidence.Stream h (EventPacket.slots true incoming)
  distinctRows : ((outgoing ++ incoming).map Prod.fst).Nodup
  records : ∀ z : Tagged, z.Genuine I.left.toFinset I.right.toFinset ↔
    ∃ i, (i,z) ∈ (if mirrored z.tag then incoming else outgoing) ∧
      NativePartners.Linked h routing.loc I.left.toFinset I.right.toFinset (mirrored z.tag) i z

theorem create_tables (I : Inputs) (legal : I.Legal) (gp : GeneralPosition I.points)
    (dis : Disjoint I.left.toFinset I.right.toFinset) (reuse : Point → Option ℕ) :
    let P := StaticCreate.program
    let a := P.marshal P.blank I.left
    let b := P.marshalUsing a.state reuse I.right
    let input := P.start b.state P.createLabel a.head b.head
    (∀ p ∈ I.right, ∀ i, reuse p=some i → (p,i) ∈ a.bases) →
    ∃ res : CallResult P.machine.State, P.evaluates input res ∧ ∃ h : Storage, ∃ t : CreationTables I h res.output,
      h.keys.card ≤ 3*(I.left.length+I.right.length)+4 ∧ t.incoming.length+t.outgoing.length ≤ I.left.length+I.right.length+4 ∧
      (∀ p ∈ I.visible, ∃ i, FingerTree.Code.read h (t.routing.loc p) 0=some (.ptr i) ∧
        ((p,i) ∈ a.bases ∨ (p,i) ∈ b.bases) ∧ FingerTree.Code.read h i 0=some (.scalar p.1) ∧ FingerTree.Code.read h i 1=some (.scalar p.2)) ∧
      ∃ leftCall rightCall bridgeCall forwardCall backwardCall : ℕ,
        res.time+leftCall+rightCall+bridgeCall+forwardCall+backwardCall ≤ 125*(I.left.length+I.right.length)+77 ∧
        (∃ l r z : Memory, ∃ cl : (machine (SourceRows.blocks false)).Call (SourceRows.At false 0 (StaticRouting.load res.state.heap a.head)) (SourceRows.At false 2 l),
          ∃ cr : (machine (SourceRows.blocks true)).Call (SourceRows.At true 0 (StaticRouting.load l.heap b.head)) (SourceRows.At true 2 r),
          ∃ cb : (machine BridgeTable.blocks).Call (BridgeTable.At 0 (StaticRouting.load r.heap (StaticRouting.first res.output))) (BridgeTable.At 6 z),
          leftCall=cl.time ∧ rightCall=cr.time ∧ bridgeCall=cb.time ∧
          ∃ xs : List Cell, xs.map Cell.point=I.visible ∧ Chain z.heap 5 xs ∧ Chain z.heap 7 xs.reverse ∧
          let pk := EventPacket.pack false z.heap (EventLinks.direction I.left I.right false)
          ∃ n k : Memory, ∃ cf : (machine (ShellIncidence.bytecode false)).Call
            (ShellIncidence.At false 0 (NativePartners.enter pk.heap pk.head (head xs))) (ShellIncidence.At false 5 n),
          let pk' := EventPacket.pack true n.heap (EventLinks.direction I.left I.right true)
          ∃ cc : (machine (ShellIncidence.bytecode true)).Call
            (ShellIncidence.At true 0 (NativePartners.enter pk'.heap pk'.head (head xs.reverse))) (ShellIncidence.At true 5 k),
            forwardCall=cf.time ∧ backwardCall=cc.time ∧ k.heap=h ∧ t.incoming=pk'.events ∧ t.outgoing=pk.events) := by
  dsimp only
  intro allowed
  obtain ⟨res,l,r,z,cl,cr,cb,ev,work,peak,space,keys,initialSize,R,src,report,⟨xs,fw,bk,coords,ids⟩,owners⟩ :=
    StaticRouting.create_routing I legal dis reuse allowed
  let S := I.left.toFinset
  let T := I.right.toFinset
  have ha : I.left=UpperChain S := legal.1
  have hb : I.right=UpperChain T := legal.2
  have both := NativePartners.both_streams (S:=S) (T:=T) gp dis z.heap R.loc xs fw bk coords ids
  dsimp only at both
  rw [←ha,←hb] at both
  obtain ⟨n,k,cf,cc,work2,_,size,ext,forwardStream,backwardStream,distinctRows,tables⟩ := both
  let pk := EventPacket.pack false z.heap (EventLinks.direction I.left I.right false)
  let pk' := EventPacket.pack true n.heap (EventLinks.direction I.left I.right true)
  let R' := extendRouting ext R
  have lo := (EventPacket.correct true n.heap (EventLinks.direction I.left I.right true)).items
  have ro := (EventPacket.correct false z.heap (EventLinks.direction I.left I.right false)).items
  let t : CreationTables I k.heap res.output := ⟨R',report,src,pk'.events,pk.events,lo,ro,forwardStream,backwardStream,distinctRows,tables⟩
  have above : xs.length ≤ I.left.length+I.right.length := by
    have un : I.visible.Nodup := (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
    have sub : I.visible.toFinset ⊆ I.points := fun _ h => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h))
    have cap := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup un] at cap
    have length : xs.length=I.visible.length := by simpa using congrArg List.length coords
    exact length ▸ cap.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  have count := NativePartners.directions_length I.left I.right
  have lsz : t.incoming.length=(EventLinks.direction I.left I.right true).length := by simpa using congrArg List.length t.leftOrder
  have rsz : t.outgoing.length=(EventLinks.direction I.left I.right false).length := by simpa using congrArg List.length t.rightOrder
  refine ⟨res,ev,k.heap,t,by omega,by omega,?_,cl.time,cr.time,cb.time,cf.time,cc.time,by omega,?_⟩
  · intro p hp
    obtain ⟨i,lk,pair,x,y⟩ := owners p hp
    have keep {a : ℕ} {f : Fin 9} {w : Word} (read : FingerTree.Code.read z.heap a f=some w) : FingerTree.Code.read k.heap a f=some w := by
      obtain ⟨row,look,field⟩ := fetch read
      simp [FingerTree.Code.read,ext _ _ look,field]
    exact ⟨i,keep lk,pair,keep x,keep y⟩
  · exact ⟨l,r,z,cl,cr,cb,rfl,rfl,rfl,xs,coords,fw,bk,n,k,cf,cc,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Merger.Physical
