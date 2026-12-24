module
public import DCH.Unified.Merger.DisjointCoreFront.OwnerLinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f : Heap} {v : Loc}

def covers (z : SiteData) (v : Loc) := v ∈ z.lo.vertex :: z.hi.vertex :: z.inner

def atSite (x : Data) (z : SiteData) (b : Bool) (i : ℕ) := (x.archive b)[i]? = some z

theorem incident_iff (g : Graph x r h) (full : x.Anchored) (m : v ∈ x.all) :
    v.incident.isSome ↔ ∃ z ∈ x.both, covers z v := by
  constructor
  · intro has
    obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp has
    obtain ⟨z,n,_,hit⟩ := g.incident _ m j e
    have nd := (List.nodup_cons.mp g.unique).2
    have first := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
    have simple := (List.nodup_append.mp (List.nodup_append.mp first).1).1
    have pos : ∃ b, z ∈ x.archive b := by
      rcases List.mem_append.mp n with a|a
      · exact ⟨false,a⟩
      exact ⟨true,a⟩
    obtain ⟨b,mb⟩ := pos
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mb
    obtain ⟨_,lo,up,_⟩ := (g.resident b).rows i hi
    refine ⟨_,n,?_⟩
    rcases hit with eq|eq|inner
    · exact List.mem_cons.mpr (.inl (List.inj_on_of_nodup_map simple lo.1 m eq).symm)
    · exact .tail _ (List.mem_cons.mpr (.inl (List.inj_on_of_nodup_map simple up.1 m eq).symm))
    exact .tail _ (.tail _ inner)
  rintro ⟨z,n,hit⟩
  exact full _ n _ hit

def readIncident : Step 35 10 :=
  .seqList [.read 0 6 2,.read 2 0 3,.read 2 1 4,.read 2 5 5]

/-- The actual locator field chooses a covering header. Return both chain
links and the owner word without disturbing the packet or root. -/
theorem readIncident_runs {s : Wide} (g : Graph x r h) (full : x.Anchored)
    (part : Split s.heap h f) (m : v ∈ x.all) (cur : s.reg 0 = .ptr v.addr)
    (covered : ∃ z ∈ x.both, covers z v) :
    ∃ t z b i, let ids := (x.archive b).map SiteData.addr
      (readIncident.toRoutine 8).Runs s t 7 s.size ∧ t.heap = s.heap ∧
      atSite x z b i ∧ v.incident = some z.addr ∧
      (z.lo.vertex.addr = v.addr ∨ z.hi.vertex.addr = v.addr ∨ v ∈ z.inner) ∧
      t.reg 2 = .ptr z.addr ∧ t.reg 3 = prev ids i ∧ t.reg 4 = next ids i ∧
      t.reg 5 = optPtr (z.owner.map OwnerRec.addr) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp ((incident_iff g full m).mpr covered)
  obtain ⟨z,mz,rfl,hit⟩ := g.incident _ m j e
  have pos : ∃ b, z ∈ x.archive b := by
    rcases List.mem_append.mp mz with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨b,mb⟩ := pos
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mb
  obtain ⟨lk,_⟩ := (g.resident b).rows i hi
  obtain ⟨k,_,src,_⟩ := locate_node g m
  obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp src
  obtain ⟨_,_,_,a,c,_,rd⟩ := (g.lanes v.side).cells k hk
  rw [eq] at rd
  let z := (x.archive b)[i]
  let ids := (x.archive b).map SiteData.addr
  let t := (((s.put 2 (.ptr z.addr)).put 3 (prev ids i)).put 4 (next ids i)).put 5
    (optPtr (z.owner.map OwnerRec.addr))
  have run : readIncident.exec s = some t := by
    simp +decide [readIncident,Step.seqList,Step.exec,Store.put,cur,part.read rd,locRow,
      e,optPtr,part.read lk,siteRow,t,z,ids]
  exact ⟨t,z,b,i,(Step.sound _ _ run).1,rfl,List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩,
    e,hit,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCoreFront
