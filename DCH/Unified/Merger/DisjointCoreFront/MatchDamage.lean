module
public import DCH.Unified.Merger.DisjointCoreFront.Lost
public import DCH.Unified.Merger.DisjointCoreFront.Owner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def compareDamage : Step 35 10 :=
  .ifEq 1 22 .skip (.ifEq 2 22 .skip (.ifEq 3 24 .skip (.ifEq 3 22 .skip
    (.ifEq 4 22 .skip (.ifEq 4 25 .skip (.clear 5))))))

def marked (s : Wide) :=
  s.reg 1 = s.reg 22 ∨ s.reg 2 = s.reg 22 ∨ s.reg 3 = s.reg 24 ∨
    s.reg 3 = s.reg 22 ∨ s.reg 4 = s.reg 22 ∨ s.reg 4 = s.reg 25

theorem compareDamage_exec (s : Wide) :
    compareDamage.exec s = some (if marked s then s else s.put 5 .nil) := by
  simp only [compareDamage,Step.exec,marked]
  split_ifs <;> simp_all

def checkDamage : Step 35 10 := .seqList [.read 0 5 5,.clear 8,.ifEq 5 8 .skip
  (.seqList [.read 5 0 1,.read 5 1 2,.read 5 2 3,.read 5 3 4,compareDamage])]

variable {x : Data} {r : ℕ} {h f : Heap} {lo hi : Loc} {b : Bool} {a : Anchors}
  {s : Wide} {o : OwnerRec} {z : SiteData}

theorem marked_iff (g : Graph x r h) (n : Neighbors x b a lo hi)
    (m : z ∈ x.both) (own : z.owner = some o)
    (left : s.reg 1 = .ptr o.left.node) (right : s.reg 2 = .ptr o.right.node)
    (west : s.reg 3 = .ptr o.leftSrc.node) (east : s.reg 4 = .ptr o.rightSrc.node)
    (pivot : s.reg 22 = .ptr a.pivot.node) (low : s.reg 24 = a.loSearch)
    (high : s.reg 25 = a.hiSearch) :
    marked s ↔ o ∈ damageOwners x lo a.pivot hi := by
  have mem : o ∈ owners x := List.mem_filterMap.mpr ⟨z,m,own⟩
  obtain ⟨c,nz⟩ : ∃ c, z ∈ x.archive c := by
    rcases List.mem_append.mp m with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp nz
  obtain ⟨_,l,r,p,q⟩ := ((g.resident c).rows i lt).2.2.2.2 o own
  have nd := (List.nodup_cons.mp g.unique).2
  have simple := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.1
  have inj {v w : Loc} (a : v ∈ x.all) (b : w ∈ x.all) : v.node = w.node ↔ v = w :=
    ⟨List.inj_on_of_nodup_map simple a b,congrArg _⟩
  obtain ⟨_,_,eq⟩ := n.span
  have L : lo ∈ x.all := inAll (b:=b) (by simp [eq])
  have V : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  have R : hi ∈ x.all := inAll (b:=b) (by simp [eq])
  rw [marked,left,right,west,east,pivot,low,high,n.left,n.right]
  simp only [Word.ptr.injEq,inj l V,inj r V,inj p L,inj p V,inj q V,inj q R]
  simp [damageOwners,incidentOwners,crossingOwners,bySource,byContact,OwnerRec.src,
    OwnerRec.dst,mem]

theorem checkDamage_runs (g : Graph x r h) (part : Split s.heap h f)
    (n : Neighbors x b a lo hi) (m : z ∈ x.both) (cur : s.reg 0 = .ptr z.addr)
    (pivot : s.reg 22 = .ptr a.pivot.node) (low : s.reg 24 = a.loSearch)
    (high : s.reg 25 = a.hiSearch) :
    ∃ t, (checkDamage.toRoutine 8).Runs s t 20 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ bank t = bank s ∧
      t.reg 5 = optPtr ((z.owner.filter (fun o => decide (o ∈ damageOwners x lo a.pivot hi))).map
        OwnerRec.addr) := by
  have pos : ∃ d, z ∈ x.archive d := by
    rcases List.mem_append.mp m with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  obtain ⟨d,mz⟩ := pos
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mz
  have lk := ((g.resident d).rows i lt).1
  rw [eq] at lk
  cases own : z.owner with
  | none =>
    let t := (s.put 5 .nil).put 8 .nil
    have ev : checkDamage.exec s = some t := by
      simp +decide [checkDamage,Step.seqList,Step.exec,cur,part.read lk,siteRow,own,optPtr,Store.put,t]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,rfl,by funext j;fin_cases j <;> rfl,rfl⟩
  | some o =>
    have rd := part.read (owner_access g m own).2.1
    let v := (((s.put 5 (.ptr o.addr)).put 8 .nil).put 1 (.ptr o.left.node)).put 2 (.ptr o.right.node)
    let y := (v.put 3 (.ptr o.leftSrc.node)).put 4 (.ptr o.rightSrc.node)
    have iff := marked_iff (s:=y) g n m own rfl rfl rfl rfl pivot low high
    have ev : checkDamage.exec s = compareDamage.exec y := by
      simp +decide [checkDamage,Step.seqList,Step.exec,cur,part.read lk,siteRow,own,optPtr,
        Store.put,rd,ownerRow,y,v]
    rw [compareDamage_exec,iff] at ev
    by_cases hit : o ∈ damageOwners x lo a.pivot hi
    · rw [ite_eq_left hit] at ev
      refine ⟨_,(Step.sound _ _ ev).1,rfl,rfl,by funext j;fin_cases j <;> rfl,?_⟩
      simp [Option.filter,hit];rfl
    rw [ite_eq_right hit] at ev
    refine ⟨_,(Step.sound _ _ ev).1,rfl,rfl,by funext j;fin_cases j <;> rfl,?_⟩
    simp [Option.filter,hit];rfl

end DCH.Unified.Merger.DisjointCoreFront
