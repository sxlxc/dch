module

public import DCH.Merger.Machine.BridgeGapOwners
public import DCH.Merger.Machine.BridgeRayBinding

/-! A horizontal gap formed over a surviving mixed edge uses the last
left source vertex as a half-open search column. A scan of the retired
equalities recovers the two public handles. Four writes attach the two
new gap faces to their permanent slots. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.GapBinding
open PointerMachine FingerTree.Code SourceSplice Overlay Capture Retarget
open scoped Classical

def loadOld : Code := .seq (assign (.copy 20 42)) (assign (.copy 21 46))
def column : Code := .seq (getX 0 30) (set 32 1)
def refresh (f : Fin 9) : Routine R F := .seq 5 (loadOld.code 5) <| .seq 5 (column.code 5) <|
  .seq 5 ((oldOwners .rightRay f).code 5) <| .seq 5 (parkOwners.code 5) (renewSlots.code 5)
def refreshTime (f : Fin 9) := loadOld.cost+column.cost+(oldOwners .rightRay f).cost+parkOwners.cost+renewSlots.cost+4

structure Updated (J : Inputs) (h k : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (e : Point×Point) (g : Bool) (a b : Cell) (searched : Bool) (left right : List Cell) : Prop where
  slots : ∃ x y : Cell,x.point=e.1 ∧ y.point=e.2 ∧
    let out : Data := ⟨a,b,y⟩
    let inc : Data := ⟨b,a,x⟩
    out.Valid (J.side g).toFinset (J.side (!g)).toFinset e.1 true ∧ inc.Valid (J.side (!g)).toFinset (J.side g).toFinset e.2 false ∧
    (out.atRow (room e.1 true)).Stored k ∧ (inc.atRow (room e.2 false)).Stored k ∧
    k=if searched then inc.paint (out.paint (setField h (loc e.2) 5 (.ptr (loc e.1))) (room e.1 true)) (room e.2 false)
      else inc.reface (out.reface h (room e.1 true)) (room e.2 false)

  terminals : searched=true → ∃x∈left,∃y∈right,x.point=e.1 ∧ y.point=e.2 ∧
    read k (room e.1 true) 2=some (.ptr y.addr) ∧ read k (room e.2 false) 2=some (.ptr x.addr)

theorem refresh_run {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) (s : Mem) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 20=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 21=nextAt (bs.map Prod.fst) .nil) (nul : s.reg 5=.nil)
    (g : Bool) (a b : Cell) (pa : s.reg 0=.ptr a.addr) (pb : s.reg 1=.ptr b.addr) (data : HasPayload s.heap a)
    {e : Point×Point} (assigned : Assigned (I.replace d p L) (gapColumn a.point) e) (inactive : ¬activeTag pre.getLast? post.head? (gapColumn a.point))
    (ls : e.1∈((I.replace d p L).side g).toFinset) (rt : e.2∈((I.replace d p L).side (!g)).toFinset)
    (event : BridgeEvent ((I.replace d p L).side g).toFinset ((I.replace d p L).side (!g)).toFinset e.1 e.2 a.point b.point)
    (gap : gapPartner (I.replace d p L) e) (used : fs++bs≠[]) (left right : List Cell) :
    ∃ t,(refresh f).Runs s t (refreshTime f) s.size ∧ Updated (I.replace d p L) s.heap t.heap loc room e g a b false left right := by
  let J := I.replace d p L
  let u := (s.put 42 (s.reg 20)).put 46 (s.reg 21)
  let v₀ := (u.put 30 (.ptr a.base)).put 30 (.scalar a.point.1)
  let v := v₀.put 32 (.scalar 1)
  have load_ : loadOld.exec s=some u := rfl
  have n : (getX 0 30).exec u=some v₀ := getX_exec data pa
  have den : (set 32 1 : Code).exec v₀=some v := rfl
  have read_ : column.exec u=some v := by simp only [column,Script.exec,n,den,Option.bind_some]
  obtain ⟨head,tail,split⟩ := List.exists_cons_of_ne_nil used
  have mem : head∈fs++bs := split ▸ List.mem_cons_self
  have retired : head.2∈I.eventSet \ J.eventSet := rows.tags ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) mem)
  have oldOwner := gap_retired_owner ok legal gone cut oldGP newGP dis newDis gap assigned inactive ⟨_,(Finset.mem_sdiff.mp retired).1⟩
  obtain ⟨edge,mix⟩ := outside_edge legal gone cut newDis assigned inactive
  obtain ⟨w,scan,heap,pl,pr,regs⟩ := lookup_edge ok legal oldGP newGP dis newDis edge assigned.2.1 oldOwner v loc cell public_ fs bs
    rows.tags rows.once rows.linked f rows.forward_ rows.backward_ fw bw 1 (by norm_num) (by simp [v,v₀,Store.put,gapColumn]) rfl nul
  let parked := (w.put 34 (w.reg 42)).put 35 (w.reg 43)
  have cp : parkOwners.exec w=some parked := rfl
  have l := (regs 0 (by decide) (by unfold selectSafe;decide)).trans pa
  have r := (regs 1 (by decide) (by unfold selectSafe;decide)).trans pb
  have lp : e.1≠p := fun h => gone ((congrArg (fun q => q∈J.points) h).mp (upperVertices_subset _ assigned.1.1))
  have rp : e.2≠p := fun h => gone ((congrArg (fun q => q∈J.points) h).mp (upperVertices_subset _ assigned.1.2.1))
  obtain ⟨x,y,px,py,sa,sb,apart,cx,cy⟩ := old.find _ _ edge mix lp rp
  obtain ⟨t,call,write,out,inc,_⟩ := renew_slots parked a b x y loc room (px ▸ pl) (py ▸ pr) l r
    (px ▸ heap ▸ sa) (py ▸ heap ▸ sb) (px ▸ py ▸ apart) (px ▸ heap ▸ cx) (py ▸ heap ▸ cy)
  rw [px,py] at write
  rw [px] at out
  rw [py] at inc
  have batch := Routine.seq_runs 5 (Script.sound _ 5 load_).1 (Routine.seq_runs 5 (Script.sound _ 5 read_).1
    (Routine.seq_runs 5 scan (Routine.seq_runs 5 (Script.sound _ 5 cp).1 (Script.sound _ 5 call).1)))
  have ws : w.size=s.size := congrArg (fun h => h.keys.card) heap
  have adj := (side_union J g).symm ▸ assigned.1
  change ((oldOwners .rightRay f).code 5).Runs v w (oldOwners .rightRay f).cost v.size at scan
  refine ⟨t,batch.mono (by change loadOld.cost+1+(column.cost+1+((oldOwners .rightRay f).cost+1+(parkOwners.cost+1+renewSlots.cost)))≤_;dsimp only [refreshTime];omega)
    (by change max s.size (max s.size (max s.size (max w.size w.size)))≤s.size;simp [ws]),⟨⟨x,y,px,py,?_,?_,out,inc,?_⟩,by simp⟩⟩
  · exact ⟨py ▸ rt,py ▸ adj,py ▸ event⟩
  · exact ⟨px ▸ ls,px ▸ adj,px ▸ event⟩
  · have h : parked.heap=s.heap := heap
    exact h ▸ write

end DCH.Merger.Physical.BridgeCode.GapBinding
