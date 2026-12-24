module

public import DCH.Merger.Machine.ReplaceGapEntry
public import DCH.Merger.Machine.BridgeGeneralBudget

/-! The separated-domain branch. On the actual splice heap allocate the
packet incidences, remove obsolete links, find the new gap if needed, and
free all transient bypass rows. The potential pays the recorded walk. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

def gapScale := 19*(iteration.cost+2)
def gapPotential (I : Inputs) := bridgePotential I ∅ 0*gapScale

private theorem charge_gap {I : Inputs} {d : Bool} {v : SpliceView} {L pre post : List Point}
    (ok : I.Legal) (legal : LegalReplace I d v.old L) (h : v.Valid (I.side d).toFinset ((I.replace d v.old L).side d).toFinset)
    (gone : v.old∉(I.replace d v.old L).points) (cut : I.visible=pre++v.old::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d v.old L).points) (dis : exclusive I) (dis' : exclusive (I.replace d v.old L))
    (seeds : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old) (bank : Bool→List BridgeCode.Saved)
    (pairs : ∀g,savedPairs (bank g)=seeds.pairs v d g) (job : Option ExecutedSearch)
    (paid : ∀w∈job,Launched (I.replace d v.old L) bank w ∧ Needed I (I.replace d v.old L) post w.finish) :
    gapTime job+gapPotential (I.replace d v.old L)≤gapPotential I+(2*L.length+21)*searchCost 0+(4*L.length+16)*gapScale := by
  have persist : PreservesSelections I (I.replace d v.old L) ∅ ∅ := fun _ _ _ _ m _ => m
  cases job with
  | none =>
    have m := settle_departures legal dis' persist 0 ∅ (by simp)
    simp only [Finset.card_empty,Nat.add_zero,Nat.zero_add] at m
    have cost := Nat.mul_le_mul_right gapScale m
    simp only [gapTime,Option.map_none,Option.getD_none,Nat.zero_add,gapPotential]
    rw [Nat.add_mul] at cost
    simp only [Nat.add_mul,Nat.mul_comm 4 L.length];omega
  | some w =>
    have total := general_search_budget ok legal h gone cut oldGP newGP dis dis' seeds bank pairs ∅ ∅ persist 0
      ∅ (by simp) (fun _ => w) (by simp) (by simp) (by simp) (some w) paid
    simpa only [Finset.sum_empty,Nat.zero_add,Nat.add_mul,gapPotential,gapScale,Nat.mul_comm 4 L.length,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using total

def gapSearchPhase : Routine Width F :=
  .seq 5 ((Caller.scopedCall prepareBridges 5).bank (R+R)) <|
    .seq 5 (((openGap.code 5).bank R).bank (R+R)) (RepairBatch.finish 4)

def gapPhaseCost (n : ℕ) := Caller.allowance R F+Capture.purge.cost+22*n+8+1+openGap.cost+1+finishToll 4

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

theorem BridgeEntry.restore {post : SplicePost was t I d p L dir l r A B es xs slots} {v : Mem} {prior room}
    (ent : BridgeEntry post prior v room) : BridgeEntry post prior ⟨t.reg,v.heap⟩ room where
  scene := ent.scene.copy rfl (fun g => (ent.ports _ (by cases g <;> decide)).symm)
    (fun g f => (ent.ports _ (by cases g <;> cases f <;> decide)).symm)
  contacts := ent.contacts
  publicRows := ent.publicRows
  carried := ent.carried
  unique := ent.unique
  private_ := ent.private_
  readRoom := ent.readRoom
  pivot := ent.pivot
  oldRooms := ent.oldRooms
  freshAway := ent.freshAway
  newRooms := ent.newRooms
  newFinite := ent.newFinite
  allRooms := ent.allRooms
  bankPrivate := ent.bankPrivate
  active := ent.active
  ports _ _ := rfl
  size := ent.size
  roomOrigin := ent.roomOrigin
  unused := ent.unused
  oldSeven := ent.oldSeven
  foreign := ent.foreign

theorem SplicePost.search_gap (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (dis' : exclusive (I.replace d p L)) (oldEvents : I.eventSet=∅)
    (atlas : Atlas I (fun g => cells g A B)) {room} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) :
    let J := I.replace d p L
    ∃(v : Mem) (room' : Point→Bool→ℕ) (ent : BridgeEntry post room v room') (u : Mem) (beforeFree : Storage) (hi : Reg→Word) (tmp : Fin (R+R)→Word) (job : Option ExecutedSearch),
      gapSearchPhase.Runs ((t.extend inner).extend outer) ((u.extend hi).extend tmp) (gapPhaseCost L.length+gapTime job) (t.size+2*L.length) ∧
      CutMarks was v.heap A B p (atlas.data p) room room' ∧
      GapResult ent.gapContext I J post.guards.right (resetGuard v.heap post.loc post.guards.right) beforeFree job ∧
      u.heap=eraseAll beforeFree (bankIds post.bank) ∧ u.heap.keys=v.heap.keys \ (bankIds post.bank).toFinset ∧
      (∀i : Reg,i∉[24,25,26,27,32,42,46] → u.reg i=t.reg i) ∧
      gapTime job+gapPotential J≤gapPotential I+(2*L.length+21)*searchCost 0+(4*L.length+16)*gapScale := by
  let J := I.replace d p L
  obtain ⟨v,room',init,⟨ent⟩,marks⟩ := post.prepare_bridges old atlas arcs private_ uniq
  let s : Mem := ⟨t.reg,v.heap⟩
  let e := ent.restore
  let m := gapState post s
  let W := e.gapContext
  have start := (Caller.scopedCall prepareBridges 5).bank_runs outer (Caller.scoped_run prepareBridges 5 inner init)
  obtain ⟨open_,prep,lg,rg⟩ := e.open_gap oldEvents
  have opened := ((openGap.code 5).bank R).bank_runs outer ((openGap.code 5).bank_runs t.reg open_)
  have separate (g f i) (mi : i∈groupIds (W.bank g) f) (q) (mq : q∈upperVertices J.points) (a : Bool) : i≠W.room q a := by
    apply ent.bankPrivate g f i mi q _ a
    have own := Finset.mem_union.mp (upperVertices_subset _ mq)
    have member (k) (mk : q∈J.side k) : q∈(post.chain k).map Cell.point := by
      rw [ent.scene.points,←legal.result.side_canonical];exact mk
    rcases own with h|h
    · exact List.mem_map.mpr (by obtain ⟨c,hc,eq⟩ := List.mem_map.mp (member false (List.mem_toFinset.mp h));exact ⟨c,List.mem_append_left _ hc,eq⟩)
    · exact List.mem_map.mpr (by obtain ⟨c,hc,eq⟩ := List.mem_map.mp (member true (List.mem_toFinset.mp h));exact ⟨c,List.mem_append_right _ hc,eq⟩)
  obtain ⟨u,k,hi,tmp,job,run,out,free,keys,_,ports⟩ := finish_run old.indexed.legal legal gone post.guards.publicCut oldGP newGP dis dis'
    W m t.reg outer prep lg rg (bankIds post.bank) (.refl _) post.bypasses.2.1 post.bypasses.1 separate
  have moved := Routine.seq_runs (5 : Fin Width) start (Routine.seq_runs (5 : Fin Width) opened run)
  have sz : m.size=s.size := congrArg Finset.card (Edit.keys ..)
  have rank : s.size=t.size+2*L.length := ent.size
  refine ⟨s,room',e,u,k,hi,tmp,job,moved.mono (by unfold gapPhaseCost;rw [show W.link=4 from rfl];omega) (by change max _ (max s.size m.size)≤_;rw [sz,rank];simp),
    marks,out,free,?_,?_,?_⟩
  · exact keys.trans (congrArg (fun x : Finset ℕ => x \ (bankIds post.bank).toFinset) (Edit.keys ..))
  · intro i ni
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
    exact (ports i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto)).trans
      ((Function.update_of_ne ni.2.2.2.2.2.2 ..).trans (Function.update_of_ne ni.2.2.2.2.2.1 ..))
  · have launch : ∀w∈job,Launched J post.bank w ∧ Needed I J post.guards.right w.finish :=
      fun w h => ⟨(out.1 w h).2.1,(out.1 w h).2.2.1⟩
    have charge := charge_gap (v:=post.view) (d:=d) (L:=L) (pre:=post.guards.left) (post:=post.guards.right)
      old.indexed.legal (by simpa only [post.old] using legal) (by simpa only [post.old] using post.valid)
      (by simpa only [post.old] using gone) (by simpa only [post.old] using post.guards.publicCut)
      oldGP (by simpa only [post.old] using newGP) dis (by simpa only [post.old] using dis')
      post.seeds post.bank post.pairs job (by simpa only [post.old] using launch)
    simpa only [post.old] using charge

end DCH.Merger.Physical.PaperReplace
