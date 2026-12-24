module

public import DCH.Merger.Machine.BridgeRelink

/-! A directed endpoint equality uses its source tip as its column.
The local route either launches FindBridge or obtains both old public
handles from the retired equality lists and refreshes the two facing
slots. Both branches publish the stable ray record in its direction. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture Retarget
open CrossingRoute (Scene)
open scoped Classical

def rayTag (left : Bool) : EventTag := if left then .leftRay else .rightRay
def rayColumn : Code := .seq (getX 36 30) (set 32 1)
def oldRay (g left : Bool) (f : Fin 9) : Routine R F := .seq 5 (rayColumn.code 5) <|
  .seq 5 ((oldOwners (rayTag left) f).code 5) <| .seq 5 (parkOwners.code 5) <| .seq 5 ((arrange g left).code 5) (relink left)
def oldRayCost (g left : Bool) (f : Fin 9) := rayColumn.cost+(oldOwners (rayTag left) f).cost+parkOwners.cost+
  (arrange g left).cost+relinkCost left+4

theorem old_ray {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (g left : Bool) (xs : Bool→List Cell) (points : ∀ j,(xs j).map Cell.point=UpperChain ((I.replace d p L).side j).toFinset)
    (a b tip : Cell) (end_ : tipOf (xs (!g)) left=some tip) (hit : found (xs g) tip=some (a,b))
    (born : tagged left a b tip∈(I.replace d p L).eventSet \ I.eventSet) (inactive : ¬activeTag pre.getLast? post.head? (tagged left a b tip))
    (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) (pt : s.reg 36=.ptr tip.addr) (data : HasPayload s.heap tip)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 42=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 46=nextAt (bs.map Prod.fst) .nil)
    (nul : s.reg 5=.nil) (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u d,room u d≠i) :
    let J := I.replace d p L
    let z := tagged left a b tip
    let e := RequestQueue.partner J z
    ∃ t,(oldRay g left f).Runs s t (oldRayCost g left f) s.size ∧
      CrossingRoute.Updated J s.heap t.heap loc room i z e (direction g left) (first a tip left) (last b tip left) false left xs := by
  let J := I.replace d p L
  let z := tagged left a b tip
  let e := RequestQueue.partner J z
  let u₀ := (s.put 30 (.ptr tip.base)).put 30 (.scalar tip.point.1)
  let u := u₀.put 32 (.scalar 1)
  have x : (getX 36 30).exec s=some u₀ := getX_exec data pt
  have one : (set 32 1 : Code).exec u₀=some u := rfl
  have column : rayColumn.exec s=some u := by simp only [rayColumn,Script.exec,x,Option.bind_some,one]
  obtain ⟨v,lookup,heap,pl,pr,regs⟩ := lookup_birth ok legal gone cut oldGP newGP dis newDis born inactive u loc cell public_
    fs bs rows.tags rows.once rows.linked f rows.forward_ rows.backward_ fw bw 1 (by norm_num) (by simp [tagged,ordinate,u,u₀,Store.put]) rfl nul
  change ((oldOwners (rayTag left) f).code 5).Runs u v (oldOwners (rayTag left) f).cost u.size at lookup
  let parked := (v.put 34 (v.reg 42)).put 35 (v.reg 43)
  have cp : parkOwners.exec v=some parked := rfl
  have keep (k : Reg) (safe : selectSafe k) (n : k∉[30,32,34,35,47]) : parked.reg k=s.reg k := by
    simp only [List.mem_cons,not_or] at n
    exact (Function.update_of_ne n.2.2.2.1 ..).trans ((Function.update_of_ne n.2.2.1 ..).trans ((regs k n.2.2.2.2.1 safe).trans
      ((Function.update_of_ne n.2.1 ..).trans ((Function.update_of_ne n.1 ..).trans (Function.update_of_ne n.1 ..)))))
  obtain ⟨w,route,mem,fa,fb,_,_,held⟩ := arrange_exec_held parked g left a b tip
    ((keep 22 (by unfold selectSafe;decide) (by decide)).trans pa) ((keep 23 (by unfold selectSafe;decide) (by decide)).trans pb)
    ((keep 36 (by unfold selectSafe;decide) (by decide)).trans pt)
  obtain ⟨l,r,geo,ls,rt,ev⟩ := ray_facing J g left (points _) (points _) end_ hit
  have actual := RequestQueue.partner_spec legal.result newGP newDis (Finset.mem_sdiff.mp born).1
  have eq : (l,r)=e := event_edge_unique upperVertex_x_injective geo.1 actual.1 z.tag geo.2.1 actual.2.1
  have h : w.heap=s.heap := mem.trans heap
  obtain ⟨t,bind,updated⟩ := relink_run (xs:=xs) legal gone cut newDis w loc room (h ▸ old) z (l,r) (direction g left) (first a tip left)
    (last b tip left) left geo inactive ls rt ev
    ((held 34 (by decide)).trans (pl.trans (congrArg (fun j : Point×Point => Word.ptr (loc j.1)) eq.symm)))
    ((held 35 (by decide)).trans (pr.trans (congrArg (fun j : Point×Point => Word.ptr (loc j.2)) eq.symm))) fa fb i
    ((held 37 (by decide)).trans ((keep 37 (by unfold selectSafe;decide) (by decide)).trans eventRow)) (h ▸ live) private_
  have batch := Routine.seq_runs 5 (Script.sound _ 5 column).1 (Routine.seq_runs 5 lookup (Routine.seq_runs 5 (Script.sound _ 5 cp).1
    (Routine.seq_runs 5 (Script.sound _ 5 route).1 bind)))
  have vs : v.size=s.size := congrArg (fun h => h.keys.card) heap
  have ws : w.size=s.size := congrArg (fun h => h.keys.card) h
  rw [eq,h] at updated
  exact ⟨t,batch.mono (by dsimp only [oldRayCost];omega) (by change max s.size (max s.size (max v.size (max v.size w.size)))≤s.size;simp [vs,ws]),updated⟩

def searchAndBind (g left : Bool) : Routine (R+R) F := .seq (low 5) (((arrange g left).code 5).bank R) (commit left)
def searchOverhead (g left : Bool) := (arrange g left).cost+1+commitCost left

theorem search_and_bind (s : Mem) (J : Inputs) (gp : NoThreeCollinear J.points) (g left : Bool)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (bank : Bool→List Saved) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (scene : Scene J s xs roots bank loc room) (a b tip : Cell) (end_ : tipOf (xs (!g)) left=some tip) (hit : found (xs g) tip=some (a,b))
    (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) (pt : s.reg 36=.ptr tip.addr)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u d,room u d≠i) (extra : Reg→Word) :
    ∃ (w : ExecutedSearch) (t : Wide),Assigned J (tagged left a b tip) w.finish ∧ Launched J bank w ∧
      (searchAndBind g left).Runs (s.extend extra) t (searchOverhead g left+searchCost w.departed.length) s.size ∧
      read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) ∧
      CrossingRoute.Updated J s.heap t.heap loc room i (tagged left a b tip) w.finish (direction g left) (first a tip left) (last b tip left) true left xs := by
  let rev := direction g left
  obtain ⟨l,r,ass,ls,rt,ev⟩ := ray_facing J g left (scene.points _) (scene.points _) end_ hit
  obtain ⟨u,route,heap,p1,p2,heads,banks,kept⟩ := arrange_exec_held s g left a b tip pa pb pt
  have lf : routed rev false=rev := by cases rev <;> rfl
  have rf : routed rev true=(!rev) := by cases rev <;> rfl
  have headerL : u.reg 16=.ptr (roots rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (heads false).trans (scene.headers (routed rev false))
  have headerR : u.reg 17=.ptr (roots (!rev)) := by simpa only [rf,show header true=(17:Reg) from rfl] using (heads true).trans (scene.headers (routed rev true))
  have moved (j : Bool) : SavedRows u j (xs (routed rev j)) (bank (routed rev j)) := let b := scene.saved (routed rev j)
    ⟨b.fits,b.live,b.sep,fun f => heap ▸ b.rows f,fun f => (banks j f).trans (b.heads f)⟩
  have both := (bracket_sound _ _ (Option.filter_eq_some_iff.mp hit).1).1.members
  have tipMem : tip∈xs (!g) := by cases left;exact List.mem_of_mem_getLast? end_;exact List.mem_of_mem_head? end_
  have lo : first a tip left∈xs rev := by cases left;exact tipMem;exact both.1
  have hi : last b tip left∈xs (!rev) := by cases left;simpa only [rev,direction,Bool.false_eq_true,ite_false,Bool.not_not,last] using both.2;exact tipMem
  obtain ⟨px,sx,cutA⟩ := List.append_of_mem lo
  obtain ⟨py,sy,cutB⟩ := List.append_of_mem hi
  obtain ⟨w,t,v,k,fin,assigned,launched,call,mx,my,vpoint,kpoint,pred,linked,out,inc,va,vb,write⟩ :=
    publish_tag J bank rev (tagged left a b tip) left ass ev ls rt gp u loc room (cutA ▸ heap ▸ scene.sources rev)
      (cutB ▸ heap ▸ scene.sources (!rev)) (cutA ▸ scene.points rev) (cutB ▸ scene.points (!rev))
      (by simpa only [lf,cutA] using moved false) (by simpa only [rf,cutB] using moved true)
      p1 p2 headerL headerR (cutA ▸ heap ▸ scene.back rev) (cutB ▸ heap ▸ scene.back (!rev)) (cutB ▸ heap ▸ scene.alive (!rev))
      (cutA ▸ heap ▸ scene.slots rev) (cutB ▸ heap ▸ scene.slots (!rev)) (cutA ▸ cutB ▸ scene.apart rev) i ((kept 37 (by decide)).trans eventRow)
      (heap ▸ live) private_ extra
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have run := Routine.seq_runs (low 5) (((arrange g left).code 5).bank_runs extra (Script.sound _ 5 route).1) call
  exact ⟨w,t,assigned,launched,run.mono (by dsimp only [searchOverhead];omega) (by simp [size]),fin ▸ pred,
    fin ▸ ⟨linked,⟨v,k,vpoint,kpoint,va,vb,out,inc,heap ▸ write⟩,
      ⟨fun _ => ⟨v,cutA ▸ mx,k,cutB ▸ my,vpoint,kpoint,out.target,inc.target⟩,by simp⟩⟩⟩

end DCH.Merger.Physical.BridgeCode.RayScan
