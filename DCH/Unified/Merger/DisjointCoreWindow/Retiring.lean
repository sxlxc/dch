module
public import DCH.Unified.Merger.DisjointCoreWindow.EraseSlots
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

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {z w : SiteData} {o q : OwnerRec} {dead : Finset ℕ}

def Pruned (dead : Finset ℕ) (z : SiteData) (o : OwnerRec) :=
  if o.addr ∈ dead then unowned z else z

structure Retiring (x : Data) (h : Heap) (tab : IncidentTable) (dead : Finset ℕ) : Prop where
  paths : ∀ v ∈ x.all, OwnerPath h v (tab v)
  sites : ∀ z ∈ x.both, ∀ o, z.owner = some o →
    (∃ p q, h.lookup z.addr = some (siteRow (Pruned dead z o) p q)) ∧
    (o.addr ∉ dead → h.lookup o.addr = some (ownerRow o z.addr))

theorem beginRetire (live : LiveGraph x r h g tab) : Retiring x g tab ∅ := by
  refine ⟨fun v m => ?_,?_⟩
  · have sp : Split g g ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
    exact Placement.follow (s:=⟨fun _ => .nil,g⟩) live.graph live.placed sp m
  intro z m o n
  obtain ⟨site,rd,_⟩ := liveOwner live m n
  exact ⟨by simpa [Pruned] using site,fun _ => rd⟩

theorem site_owner_apart (graph : Graph x r h) (m : z ∈ x.both) (n : z.owner = some o)
    (k : w ∈ x.both) (e : w.owner = some q) :
    z.addr ≠ q.addr ∧ (z.addr = w.addr ↔ o.addr = q.addr) := by
  obtain ⟨⟨_,_,a⟩,b,_⟩ := owner_access graph m n
  obtain ⟨⟨_,_,c⟩,d,_⟩ := owner_access graph k e
  constructor
  · intro eq
    rw [eq,d] at a
    have bad := congrFun (Option.some.inj a) 6
    change Word.nil = .scalar _ at bad
    contradiction
  constructor
  · intro eq
    rw [eq,c] at a
    have val := congrFun (Option.some.inj a) 5
    change optPtr (w.owner.map OwnerRec.addr) = optPtr (z.owner.map OwnerRec.addr) at val
    simpa [e,n,optPtr] using val.symm
  intro eq
  rw [eq,d] at b
  exact Word.ptr.inj (congrFun (Option.some.inj b.symm) 5)

def retire (h : Heap) (tab : IncidentTable) (z : SiteData) (o : OwnerRec) :=
  (updField (eraseIndex h tab o) (some z.addr) 5 .nil).erase o.addr

theorem retire_keys (h : Heap) (tab : IncidentTable) (z : SiteData) (o : OwnerRec) :
    (retire h tab z o).keys = h.keys.erase o.addr := by
  simp [retire,eraseIndex,eraseSlots,Finmap.keys_erase]

theorem eraseIndex_keep (graph : Graph x r h) (fresh : ∀ v ∈ x.all, (tab v).addr ∉ h)
    (m : o ∈ owners x) (g : Heap) (i : ℕ) (k : i ∈ h) :
    (eraseIndex g tab o).lookup i = g.lookup i := by
  have ne (v) (n : v ∈ x.all) : (tab v).addr ≠ i := fun eq => fresh _ n (eq.symm ▸ k)
  obtain ⟨l,r,a,b⟩ := Placement.ownerEnds graph o m
  exact eraseSlots_away (ne _ l) (ne _ r) (ne _ a) (ne _ b)

theorem retire_site (graph : Graph x r h) (fresh : ∀ v ∈ x.all, (tab v).addr ∉ h)
    (st : Retiring x g tab dead) (m : z ∈ x.both) (n : z.owner = some o)
    (k : w ∈ x.both) (e : w.owner = some q) :
    (∃ p t, (retire g tab z o).lookup w.addr = some (siteRow (Pruned (insert o.addr dead) w q) p t)) ∧
    (q.addr ∉ insert o.addr dead → (retire g tab z o).lookup q.addr = some (ownerRow q w.addr)) := by
  obtain ⟨⟨p,t,site⟩,row⟩ := st.sites w k q e
  obtain ⟨⟨_,_,rd⟩,lk,_⟩ := owner_access graph k e
  have keep := eraseIndex_keep graph fresh (List.mem_filterMap.mpr ⟨z,m,n⟩ : o ∈ owners x) g
  obtain ⟨ne,iff⟩ := site_owner_apart graph k e m n
  constructor
  · refine ⟨p,t,?_⟩
    rw [retire,Finmap.lookup_erase_ne ne]
    by_cases same : w.addr = z.addr
    · rw [← same,updField_lookup_self _ _ ((keep _ (Finmap.mem_of_lookup_eq_some rd)).trans site)]
      simp only [Pruned,Finset.mem_insert,iff.mp same,true_or,ite_true]
      congr 1
      split <;> funext i <;> fin_cases i <;> rfl
    rw [updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm same)),
      keep _ (Finmap.mem_of_lookup_eq_some rd),site]
    simp [Pruned,mt iff.mpr same]
  intro alive
  obtain ⟨diff,old⟩ := not_or.mp (mt Finset.mem_insert.mpr alive)
  rw [retire,Finmap.lookup_erase_ne diff,
    updField_lookup_ne _ _ (mt Option.some.inj (site_owner_apart graph m n k e).1),
    keep _ (Finmap.mem_of_lookup_eq_some lk),row old]

end DCH.Unified.Merger.DisjointCoreWindow
