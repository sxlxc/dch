module
public import DCH.Unified.Merger.DisjointCoreWindow.ClearOwners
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

variable {x : Data} {r : ℕ} {h g k : Heap} {a tab : IncidentTable}
  {dead : Finset ℕ} {v : Loc}

def SurvivingSlots (x : Data) (v : Loc) (i : IncidentRec) (dead : Finset ℕ) : Prop :=
  i.contactLeft.toFinset = (byContact x v false).image OwnerRec.addr \ dead ∧
  i.contactRight.toFinset = (byContact x v true).image OwnerRec.addr \ dead ∧
  i.sourceLeft.toFinset = (bySource x v false).image OwnerRec.addr \ dead ∧
  i.sourceRight.toFinset = (bySource x v true).image OwnerRec.addr \ dead

theorem ReleaseLog.static (log : ReleaseLog x g a ∅ k tab dead) (v : Loc) :
    (tab v).addr = (a v).addr ∧ (tab v).originLeftSite = (a v).originLeftSite ∧
      (tab v).originRightSite = (a v).originRightSite ∧ (tab v).hitSites = (a v).hitSites := by
  induction log with
  | start => exact ⟨rfl,rfl,rfl,rfl⟩
  | add _ _ _ _ ih => exact ih

private theorem dropSlot {field : Option ℕ} {ref : OwnerRec → Loc} {q : OwnerRec}
    (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (mv : v ∈ x.all) (m : q ∈ owners x) (n : ref q ∈ x.all)
    (inj : ∀ o ∈ owners x, ref o = v → q.addr = o.addr → q = o)
    (eq : field.toFinset =
      ((owners x).toFinset.filter fun o => ref o = v).image OwnerRec.addr \ dead)
    (fresh : q.addr ∉ dead) :
    (if (tab (ref q)).addr = (tab v).addr then none else field).toFinset =
      ((owners x).toFinset.filter fun o => ref o = v).image OwnerRec.addr \ insert q.addr dead := by
  have iff : (tab (ref q)).addr = (tab v).addr ↔ ref q = v := by
    rw [(log.static _).1,(log.static _).1]
    exact ⟨live.placed.inj _ (List.mem_toFinset.mpr n) _ (List.mem_toFinset.mpr mv),
      fun e => by rw [e]⟩
  have has : q.addr ∈ field.toFinset ↔ ref q = v := by
    rw [eq,Finset.mem_sdiff,Finset.mem_image]
    constructor
    · rintro ⟨⟨o,k,addr⟩,_⟩
      obtain ⟨p,r⟩ := Finset.mem_filter.mp k
      exact (inj o (List.mem_toFinset.mp p) r addr.symm).symm ▸ r
    exact fun e => ⟨⟨q,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,e⟩,rfl⟩,fresh⟩
  rw [if_congr (iff.trans has.symm) rfl rfl]
  have right : ((owners x).toFinset.filter fun o => ref o = v).image OwnerRec.addr \
      insert q.addr dead = field.toFinset.erase q.addr := by
    rw [eq];ext;simp;tauto
  rw [right]
  split
  next h =>
    cases field with
    | none => simp at h
    | some i =>
      have e : q.addr = i := Finset.mem_singleton.mp h
      rw [e];simp
  next h => exact (Finset.erase_eq_of_notMem h).symm

theorem ReleaseLog.slots {I : Inputs} {K : Finset Point} {u : Name}
    (log : ReleaseLog x g a ∅ k tab dead) (live : LiveGraph x r h g a)
    (l : Logical x I K u) (mv : v ∈ x.all) : SurvivingSlots x v (tab v) dead := by
  induction log with
  | start =>
    have s := live.owners _ mv
    simpa only [SurvivingSlots,Finset.sdiff_empty] using And.intro s.left
      (And.intro s.right (And.intro s.before s.after))
  | @add k tab d z o prev m n fresh ih =>
    have mem : o ∈ owners x := List.mem_filterMap.mpr ⟨z,m,n⟩
    obtain ⟨ll,rr,ls,rs⟩ := Placement.ownerEnds live.graph o mem
    have inj (p) (m : p ∈ owners x) := owner_injective live.graph l mem m
    exact ⟨dropSlot (ref:=fun o => o.dst false) live prev mv mem ll (fun p m _ => inj p m) ih.1 fresh,
      dropSlot (ref:=fun o => o.dst true) live prev mv mem rr (fun p m _ => inj p m) ih.2.1 fresh,
      dropSlot (ref:=fun o => o.src false) live prev mv mem ls (fun p m _ => inj p m) ih.2.2.1 fresh,
      dropSlot (ref:=fun o => o.src true) live prev mv mem rs (fun p m _ => inj p m) ih.2.2.2 fresh⟩

end DCH.Unified.Merger.DisjointCoreWindow
