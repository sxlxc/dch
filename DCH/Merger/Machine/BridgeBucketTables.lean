module

public import DCH.Merger.Machine.BridgeBucketEdit

/-! The reverse index produced in creation satisfies the dynamic
bucket invariant. Its size bound follows from the geometric event
incidence at each visible vertex. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

variable {I : Inputs} {h : Storage} {out : List ℕ}

def streamRows (tab : CreationTables I h out) := tab.outgoing ++ tab.incoming
def endpoint (tab : CreationTables I h out) (z : Tagged) := tab.routing.loc (RequestQueue.partner I z).2
def handles (tab : CreationTables I h out) := (I.visible.map tab.routing.loc).toFinset
def bucketRows (tab : CreationTables I h out) (a : ℕ) := (bucket (streamRows tab) (endpoint tab) a).toFinset

theorem bucket_member (tab : CreationTables I h out) {i a : ℕ} :
    i ∈ bucketRows tab a ↔ ∃ z, (i,z) ∈ streamRows tab ∧ endpoint tab z = a := by
  simp only [bucketRows,bucket,List.mem_toFinset,List.mem_reverse,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,z⟩,⟨m,e⟩,rfl⟩
    exact ⟨z,m,e⟩
  · rintro ⟨z,m,e⟩
    exact ⟨(i,z),⟨m,e⟩,rfl⟩

private theorem label_mem (tab : CreationTables I h out) {q : ℕ × Tagged} (m : q ∈ streamRows tab) :
    q.2 ∈ I.eventSet := by
  rw [←tab.labels_eq]
  simpa [CreationTables.labels,streamRows,or_comm] using List.mem_map_of_mem (f := Prod.snd) m

private theorem event_key (tab : CreationTables I h out) {q : ℕ × Tagged} (m : q ∈ streamRows tab) :
    ∃ x, read h q.1 0 = some (.scalar x) := by
  rcases List.mem_append.mp m with f|b
  · exact ⟨_,event_col tab.forwardStream f⟩
  · exact ⟨_,event_col tab.backwardStream b⟩

/-- The ordinary partner tables returned by creation determine the exact
bucket membership of every visible handle in the widened heap. -/
theorem represented_tables (tab : CreationTables I h out) (ok : I.Legal)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    (base : ∀ p ∈ I.visible, ∃ i, read h (tab.routing.loc p) 0 = some (.ptr i)) :
    Represents h (extendIndex (fun _ => .nil) (endpoint tab) (streamRows tab)) (handles tab) (bucketRows tab) := by
  have root_word {a} (ha : a ∈ handles tab) : ∃ i, read h a 0 = some (.ptr i) := by
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact base p m
  have separate {a} (ha : a ∈ handles tab) : a ∉ (streamRows tab).map Prod.fst := by
    rintro hits
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hits
    obtain ⟨i,ptr⟩ := root_word ha
    obtain ⟨x,scalar⟩ := event_key tab m
    simp_all
  have dest {q} (m : q ∈ streamRows tab) : endpoint tab q.2 ∈ handles tab :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (mem_upperChain.mpr (RequestQueue.partner_spec ok gp ex (label_mem tab m)).1.2.1))
  constructor
  · intro a ma
    obtain ⟨_,r⟩ := root_word ma
    obtain ⟨_,lk,_⟩ := fetch r
    exact Finmap.mem_of_lookup_eq_some lk
  · intro a _ i mem
    obtain ⟨z,hit,_⟩ := (bucket_member tab).mp mem
    obtain ⟨_,r⟩ := event_key tab hit
    obtain ⟨_,lk,_⟩ := fetch r
    exact ⟨Finmap.mem_of_lookup_eq_some lk,fun root => separate root (List.mem_map_of_mem (f := Prod.fst) hit)⟩
  · intro a _ b _ i ha hb
    obtain ⟨z,zmem,za⟩ := (bucket_member tab).mp ha
    obtain ⟨w,wmem,wb⟩ := (bucket_member tab).mp hb
    have eq : (i,z)=(i,w) := List.inj_on_of_nodup_map tab.distinctRows zmem wmem rfl
    exact za.symm.trans ((congrArg (fun q : ℕ × Tagged => endpoint tab q.2) eq).trans wb)
  · intro a ma
    obtain ⟨head,tail⟩ := bucket_links (streamRows tab) (endpoint tab) a tab.distinctRows (separate ma)
      (fun _ m => separate (dest m))
    exact ⟨_,⟨head,tail⟩,List.nodup_reverse.mpr (((List.filter_sublist ..).map Prod.fst).nodup tab.distinctRows),rfl⟩

/-- Charge a chain traversal to the geometric bound at its right endpoint.
The machine does not test its length. -/
theorem geometric_capacity (tab : CreationTables I h out) (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) {a : ℕ} (root : a ∈ handles tab) : (bucketRows tab a).card ≤ 6 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp root)
  let chosen := (streamRows tab).filter (fun q => decide (endpoint tab q.2 = tab.routing.loc p))
  have subset_ : (chosen.map Prod.snd).toFinset ⊆ incident I p := by
    intro z hz
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨source,same⟩ := List.mem_filter.mp m
    have issued := label_mem tab source
    have assigned := RequestQueue.partner_spec ok gp ex issued
    have eq := tab.routing.injective assigned.1.2.1 (mem_upperChain.mp hp) (of_decide_eq_true same)
    exact Finset.mem_filter.mpr ⟨issued,_,assigned,Or.inr eq⟩
  have ndf : (chosen.map Prod.snd).Nodup := ((List.filter_sublist ..).map Prod.snd).nodup (labels_nodup tab ok gp ex)
  have bound := (Finset.card_le_card subset_).trans (incident_card ok gp ex p)
  rw [List.toFinset_card_of_nodup ndf,List.length_map] at bound
  change ((chosen.map Prod.fst).reverse.toFinset).card ≤ 6
  exact (List.toFinset_card_le _).trans (by simpa using bound)

def removeAt (rev : Bool) : Routine R 10 :=
  .seq 5 ((load 36 (Fin.castAdd 1 (rightField rev)) 30 : WideCode).code 5) ((seekRow 5).code 5)

/-- Beginning with a physical pointer to an old event row, use its saved
partner to retire it. The same procedure applies to a previously edited
index with the invariant and degree bound reestablished. -/
theorem retire_at (rev : Bool) (s : WideMem) {idx : Index} {owners : Finset ℕ} {rows : ℕ → Finset ℕ}
    (valid : Represents h idx owners rows) {a i : ℕ} (root : a ∈ owners) (event : i ∈ rows a)
    (cap : (rows a).card ≤ 6) (hp : s.heap = place h idx) (target : s.reg 36 = .ptr i)
    (partner : read h i (rightField rev) = some (.ptr a)) :
    ∃ t idx', (removeAt rev).Runs s t 30 s.size ∧ t.heap = place h idx' ∧
      Represents h idx' owners (Function.update rows a ((rows a).erase i)) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  let u := s.put 30 (.ptr a)
  have rd : (load 36 (Fin.castAdd 1 (rightField rev)) 30 : WideCode).exec s = some u := readOld hp target partner
  obtain ⟨t,idx',remove,heap,post,frame⟩ := retire u valid root event cap hp (show u.reg 30 = .ptr a by simp [u,Store.put]) target
  exact ⟨t,idx',by simpa [removeAt,u,Store.put,Store.size,load,Script.cost] using Routine.seq_runs 5 (Script.sound _ 5 rd).1 remove,
    heap,post,fun k b c => (frame k b c).trans (Function.update_of_ne b ..)⟩

/-- No bucket membership, owner pointer or numerical capacity is needed
from the caller on the index built by the creation sweeps. -/
theorem retire_created (tab : CreationTables I h out) (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) (base : ∀ p ∈ I.visible, ∃ i, read h (tab.routing.loc p) 0 = some (.ptr i))
    (rev : Bool) {i : ℕ} {z : Tagged} (m : (i,z) ∈ if rev then tab.incoming else tab.outgoing)
    (s : WideMem) (hp : s.heap = place h (extendIndex (fun _ => .nil) (endpoint tab) (streamRows tab)))
    (target : s.reg 36 = .ptr i) :
    ∃ t idx', (removeAt rev).Runs s t 30 s.size ∧ t.heap = place h idx' ∧
      Represents h idx' (handles tab) (Function.update (bucketRows tab) (endpoint tab z)
        ((bucketRows tab (endpoint tab z)).erase i)) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  have old : (i,z) ∈ streamRows tab := by
    cases rev
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ m
  have chosen : endpoint tab z ∈ handles tab := List.mem_toFinset.mpr
    (List.mem_map_of_mem (mem_upperChain.mpr (RequestQueue.partner_spec ok gp ex (label_mem tab old)).1.2.1))
  exact retire_at rev s (represented_tables tab ok gp ex base) chosen ((bucket_member tab).mpr ⟨z,old,rfl⟩)
    (geometric_capacity tab ok gp ex chosen) hp target ((table_ports tab ok gp ex rev _ m).1)

end DCH.Merger.Physical.BridgeCode.EventIndex
