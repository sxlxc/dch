module
public import DCH.Unified.Merger.DisjointCore.Live
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open TieBookWrapper (Heap Split)
open scoped Classical

open FingerTree24Mut (Step)
open InitLane (Wide)

def readDamageOwners : Step 35 10 := .seqList [
  .read 0 6 3,.read 1 6 4,.read 2 6 5,.read 4 0 6,.read 4 1 7,
  .read 3 2 8,.read 4 2 9,.read 4 3 10,.read 5 3 11]

def readDamageOwnersRoutine := readDamageOwners.toRoutine 12

def damageAddresses (t : Wide) :=
  (addressSet (t.reg 6) ∪ addressSet (t.reg 7)) ∪
    ((addressSet (t.reg 8) ∪ addressSet (t.reg 9)) ∪
     (addressSet (t.reg 10) ∪ addressSet (t.reg 11)))

theorem owner_injective_before {x : Data} {h r I H u} (g : Graph x r h) (l : BareLogical x I H u)
    {o q : OwnerRec} (a : o ∈ owners x) (b : q ∈ owners x) (eq : o.addr = q.addr) : o = q := by
  obtain ⟨s,m,os⟩ := List.mem_filterMap.mp a
  obtain ⟨z,n,oz⟩ := List.mem_filterMap.mp b
  obtain ⟨_,lk,p⟩ := owner_access g m os
  obtain ⟨_,rd,d⟩ := owner_access g n oz
  rw [eq,rd] at lk
  have node : q.leftSrc.node = o.leftSrc.node :=
    Word.ptr.inj (congrFun (Option.some.inj lk) 2)
  have nd := (List.nodup_cons.mp g.unique).2
  have simple := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.1
  exact owner_source_unique_before g l a b (List.inj_on_of_nodup_map simple (p false) (d false) node.symm)

theorem owner_injective {x : Data} {h r I H u} (g : Graph x r h) (l : Logical x I H u)
    {o q : OwnerRec} (a : o ∈ owners x) (b : q ∈ owners x) (eq : o.addr = q.addr) : o = q :=
  owner_injective_before g l.bare a b eq

/-- Ports 0, 1 and 2 are the predecessor, pivot and successor locators.
The result is the six optional owner addresses in ports 6 through 11. -/
theorem readDamageOwnersRoutine_runs {x : Data} {h g f r I H u tab} (live : LiveGraph x r h g tab)
    (l : Logical x I H u) {s : Wide} {lo hi : Loc} {a : Anchors} (part : Split s.heap g f)
    (left : s.reg 0 = .ptr lo.addr) (pivot : s.reg 1 = .ptr a.pivot.addr)
    (right : s.reg 2 = .ptr hi.addr)
    (ml : lo ∈ x.all) (mp : a.pivot ∈ x.all) (mr : hi ∈ x.all) :
    ∃ t, readDamageOwnersRoutine.Runs s t 17 s.size ∧ t.heap = s.heap ∧
      damageAddresses t = (damageOwners x lo a.pivot hi).image OwnerRec.addr ∧
      (owners x).toFinset.filter (fun o => o.addr ∈ damageAddresses t) =
        damageOwners x lo a.pivot hi := by
  have il := live.indexed ml part
  have ij := live.indexed mp part
  have ik := live.indexed mr part
  have li := live.owners _ ml
  have lj := live.owners _ mp
  have lk := live.owners _ mr
  obtain ⟨rl,hl,al,_⟩ := il.loc
  obtain ⟨rp,hp,ap,_⟩ := ij.loc
  obtain ⟨rr,hr,ar,_⟩ := ik.loc
  let w := ((s.put 3 (.ptr (tab lo).addr)).put 4 (.ptr (tab a.pivot).addr)).put 5 (.ptr (tab hi).addr)
  let t := (((((w.put 6 (incidentRow (tab a.pivot) 0)).put 7 (incidentRow (tab a.pivot) 1)).put 8
    (incidentRow (tab lo) 2)).put 9 (incidentRow (tab a.pivot) 2)).put 10 (incidentRow (tab a.pivot) 3)).put 11 (incidentRow (tab hi) 3)
  have go : readDamageOwners.exec s = some t := by
    simp +decide [readDamageOwners,Step.seqList,Step.exec,Store.put,left,pivot,right,
      hl,hp,hr,al,ap,ar,il.record,ij.record,ik.record,t,w]
  have out : damageAddresses t = (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
    change (addressSet (optPtr (tab a.pivot).contactLeft) ∪ addressSet (optPtr (tab a.pivot).contactRight)) ∪
      ((addressSet (optPtr (tab lo).sourceLeft) ∪ addressSet (optPtr (tab a.pivot).sourceLeft)) ∪
       (addressSet (optPtr (tab a.pivot).sourceRight) ∪ addressSet (optPtr (tab hi).sourceRight))) = _
    simp only [addressSet_opt,lj.left,lj.right,li.before,lj.before,lj.after,lk.after,
      damageOwners,incidentOwners,crossingOwners,Finset.image_union]
  refine ⟨t,(Step.sound _ _ go).1,rfl,out,?_⟩
  have sub {o} (m : o ∈ damageOwners x lo a.pivot hi) : o ∈ owners x := by
    simp only [damageOwners,incidentOwners,crossingOwners,bySource,byContact,
      Finset.mem_union,Finset.mem_filter,List.mem_toFinset] at m
    tauto
  ext o
  rw [out,Finset.mem_filter,List.mem_toFinset,Finset.mem_image]
  constructor
  · rintro ⟨m,q,n,e⟩
    exact owner_injective live.graph l (sub n) m e ▸ n
  exact fun m => ⟨sub m,o,m,rfl⟩

end DCH.Unified.Merger.DisjointCoreFront
