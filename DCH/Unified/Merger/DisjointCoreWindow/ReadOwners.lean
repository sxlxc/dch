module
public import DCH.Unified.Merger.DisjointCoreWindow.DirectLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {lo hi : Loc}
  {I : Inputs} {K : Finset Point} {u : Name} {s : Wide} {a : Anchors} {b : Bool}

def route : Step 35 10 := .seqList [
  .copy 1 30,.copy 9 31,.read 0 1 2,.copy 0 1,.read 1 3 0]

def loadDamage : Routine 35 10 :=
  .seq 5 (route.toRoutine 5) (.seq 5 readDamageOwnersRoutine ((Step.clear 5).toRoutine 5))

structure PortsReady (a : Anchors) (packet root : Word) (s : Wide) : Prop where
  left : s.reg 0 = a.loLoc
  center : s.reg 1 = .ptr a.pivot.addr
  right : s.reg 2 = a.hiLoc
  packetPtr : s.reg 30 = packet
  rootPtr : s.reg 31 = root

theorem owners_mem {o : OwnerRec} (m : o ∈ damageOwners x lo a.pivot hi) : o ∈ owners x := by
  simp only [damageOwners,incidentOwners,crossingOwners,bySource,byContact,
    Finset.mem_union,Finset.mem_filter,List.mem_toFinset] at m
  tauto

theorem port_mem {i : ℕ} : Word.ptr i ∈ ownerWords s ports ↔ i ∈ damageAddresses s := by
  have ptr (w : Word) : i ∈ addressSet w ↔ Word.ptr i = w := by
    cases w <;> simp [addressSet]
  change Word.ptr i ∈ [s.reg 6,s.reg 7,s.reg 8,s.reg 9,s.reg 10,s.reg 11] ↔ _
  simp [damageAddresses,ptr]

def loaded (v : Wide) (a b c : IncidentRec) :=
  let w := ((v.put 3 (.ptr a.addr)).put 4 (.ptr b.addr)).put 5 (.ptr c.addr)
  ((((((w.put 6 (incidentRow b 0)).put 7 (incidentRow b 1)).put 8
    (incidentRow a 2)).put 9 (incidentRow b 2)).put 10 (incidentRow b 3)).put 11
      (incidentRow c 3)).put 5 .nil

theorem loaded_opt (v : Wide) (a b c : IncidentRec) (j : Fin 6) :
    ∃ w, (loaded v a b c).reg (ownerPort j) = optPtr w := by
  fin_cases j
  · exact ⟨b.contactLeft,rfl⟩
  · exact ⟨b.contactRight,rfl⟩
  · exact ⟨a.sourceLeft,rfl⟩
  · exact ⟨b.sourceLeft,rfl⟩
  · exact ⟨b.sourceRight,rfl⟩
  exact ⟨c.sourceRight,rfl⟩

theorem loaded_img (live : LiveGraph x r h g tab) (v : Wide)
    (ml : lo ∈ x.all) (mp : a.pivot ∈ x.all) (mh : hi ∈ x.all) :
    damageAddresses (loaded v (tab lo) (tab a.pivot) (tab hi)) =
      (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
  have li := live.owners _ ml
  have lj := live.owners _ mp
  have lk := live.owners _ mh
  change (addressSet (optPtr (tab a.pivot).contactLeft) ∪ addressSet (optPtr (tab a.pivot).contactRight)) ∪
    ((addressSet (optPtr (tab lo).sourceLeft) ∪ addressSet (optPtr (tab a.pivot).sourceLeft)) ∪
     (addressSet (optPtr (tab a.pivot).sourceRight) ∪ addressSet (optPtr (tab hi).sourceRight))) = _
  simp only [addressSet_opt,lj.left,lj.right,li.before,lj.before,lj.after,lk.after,
    damageOwners,incidentOwners,crossingOwners,Finset.image_union]

theorem loadDamage_runs (live : LiveGraph x r h g tab) (l : Logical x I K u)
    (part : Split s.heap g f) (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ t, loadDamage.Runs s t 29 s.size ∧ t.heap = s.heap ∧ PortsReady a (s.reg 1) (s.reg 9) t ∧
      t.reg 5 = .nil ∧ (∀ j ∈ ports, OwnerInput x (t.reg (ownerPort j))) ∧
      damageAddresses t = (damageOwners x lo a.pivot hi).image OwnerRec.addr ∧
      (owners x).toFinset.filter (fun o => o.addr ∈ damageAddresses t) = damageOwners x lo a.pivot hi := by
  obtain ⟨pre,post,e⟩ := n.span
  have mem (v : Loc) (m : v ∈ [lo,a.pivot,hi]) : v ∈ x.all :=
    inAll (b:=b) (by simp [e];simp at m;tauto)
  have ml := mem lo (by simp)
  have mp := mem a.pivot (by simp)
  have mh := mem hi (by simp)
  have lk := part.read (live.placed.loc _ (List.mem_toFinset.mpr mp) _ rd.loc)
  let v := ((((s.put 30 (s.reg 1)).put 31 (s.reg 9)).put 2 a.hiLoc).put 1 (s.reg 0)).put 0 a.loLoc
  have ev : route.exec s = some v := by
    simp +decide [route,Step.seqList,Step.exec,Store.put,cur,lk,pinned,Anchors.row,locRow,v]
  have first : (route.toRoutine 5).Runs s v 9 s.size := (Step.sound _ _ ev).1
  obtain ⟨rl,hl,al,_⟩ := (live.indexed ml part).loc
  obtain ⟨rp,hp,ap,_⟩ := (live.indexed mp part).loc
  obtain ⟨rr,hr,ar,_⟩ := (live.indexed mh part).loc
  let w := ((v.put 3 (.ptr (tab lo).addr)).put 4 (.ptr (tab a.pivot).addr)).put 5 (.ptr (tab hi).addr)
  let z := (((((w.put 6 (incidentRow (tab a.pivot) 0)).put 7 (incidentRow (tab a.pivot) 1)).put 8
    (incidentRow (tab lo) 2)).put 9 (incidentRow (tab a.pivot) 2)).put 10
      (incidentRow (tab a.pivot) 3)).put 11 (incidentRow (tab hi) 3)
  have go : readDamageOwners.exec v = some z := by
    have left : v.reg 0 = .ptr lo.addr := n.lo
    have pivot : v.reg 1 = .ptr a.pivot.addr := cur
    have right : v.reg 2 = .ptr hi.addr := n.hi
    change v.heap.lookup _ = _ at hl hp hr
    have record (q) (m : q ∈ x.all) : v.heap.lookup (tab q).addr = some (incidentRow (tab q)) :=
      (live.indexed m part).record
    simp +decide [readDamageOwners,Step.seqList,Step.exec,Store.put,left,pivot,right,
      hl,hp,hr,al,ap,ar,record _ ml,record _ mp,record _ mh,z,w]
  have run : readDamageOwnersRoutine.Runs v z 17 v.size := (Step.sound _ _ go).1
  let out := loaded v (tab lo) (tab a.pivot) (tab hi)
  have img := loaded_img (a:=a) live v ml mp mh
  have final : ((Step.clear 5).toRoutine 5).Runs z out 1 z.size := (Step.sound _ _ rfl).1
  refine ⟨out,(Routine.seq_runs 5 first (Routine.seq_runs 5 run final)).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl)),rfl,⟨rfl,cur,rfl,rfl,rfl⟩,rfl,?_,img,?_⟩
  · intro j m
    obtain ⟨w,ew⟩ := loaded_opt v (tab lo) (tab a.pivot) (tab hi) j
    cases w with
    | none => exact .inl ew
    | some i =>
      have hit : Word.ptr i ∈ ownerWords out ports := List.mem_map.mpr ⟨j,m,ew⟩
      obtain ⟨o,mo,rfl⟩ := Finset.mem_image.mp (img ▸ port_mem.mp hit :
        i ∈ (damageOwners x lo a.pivot hi).image OwnerRec.addr)
      exact .inr ⟨o,owners_mem mo,ew⟩
  ext o
  rw [show damageAddresses out = _ from img,Finset.mem_filter,List.mem_toFinset,Finset.mem_image]
  constructor
  · rintro ⟨m,q,n,eq⟩
    exact owner_injective live.graph l (owners_mem n) m eq ▸ n
  exact fun m => ⟨owners_mem m,o,m,rfl⟩

end DCH.Unified.Merger.DisjointCoreWindow
