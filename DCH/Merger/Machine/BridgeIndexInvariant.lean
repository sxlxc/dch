module

public import DCH.Merger.Machine.BridgeIndexReplacement

/-! Use the geometric incidence invariant on successive replacements.
The parked lists can be recovered from any represented index, including
one built by local index edits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def visibleHandles (I : Inputs) (loc : Point → ℕ) := (I.visible.map loc).toFinset

/-- Creation supplies an injective address for each issued event and the
full geometric membership function used in replacement. The addresses
are recovered from the two native event streams. -/
theorem creation_addresses {I : Inputs} {h : Storage} {out : List ℕ} (tab : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃ addr : Tagged → ℕ, Set.InjOn addr I.eventSet ∧ Names (streamRows tab) addr I.eventSet ∧
      bucketRows tab = geometryRows I tab.routing.loc addr := by
  have issued (z : Tagged) : z ∈ I.eventSet ↔ z ∈ (streamRows tab).map Prod.snd := by
    rw [←tab.labels_eq]
    simp [CreationTables.labels,streamRows,or_comm]
  have exists_ (z : Tagged) (hz : z ∈ I.eventSet) : ∃ i, (i,z) ∈ streamRows tab := by
    obtain ⟨⟨i,_⟩,m,rfl⟩ := List.mem_map.mp ((issued z).mp hz)
    exact ⟨i,m⟩
  let addr := fun z => if h : z ∈ I.eventSet then (exists_ z h).choose else 0
  have uses {z} (hz : z ∈ I.eventSet) : (addr z,z) ∈ streamRows tab := by
    simpa only [addr,dite_eq_left hz] using (exists_ z hz).choose_spec
  have names : Names (streamRows tab) addr I.eventSet := by
    intro i z
    constructor
    · intro m
      have hz := (issued z).mpr (List.mem_map_of_mem (f := Prod.snd) m)
      have same : (addr z,z)=(i,z) := List.inj_on_of_nodup_map (labels_nodup tab ok gp ex) (uses hz) m rfl
      exact ⟨congrArg Prod.fst same,hz⟩
    · rintro ⟨rfl,m⟩
      exact uses m
  refine ⟨addr,?_,names,?_⟩
  · intro z hz w hw same
    have eq : (addr z,z)=(addr w,w) := List.inj_on_of_nodup_map tab.distinctRows (uses hz) (uses hw) same
    exact congrArg Prod.snd eq
  · funext a
    ext i
    rw [bucket_member,geometry_mem]
    constructor
    · rintro ⟨z,m,owner⟩
      obtain ⟨id,member⟩ := (names i z).mp m
      exact ⟨z,member,owner,id⟩
    · rintro ⟨z,m,owner,id⟩
      exact ⟨z,(names i z).mpr ⟨id,m⟩,owner⟩

/-- Every represented geometric bucket has at most six event addresses,
independently of any intervening list insertion order or prior edit. -/
theorem capacity_after {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {loc : Point → ℕ} (locInj : Set.InjOn loc (upperVertices I.points)) (addr : Tagged → ℕ)
    {a : ℕ} (owner : a ∈ visibleHandles I loc) : (geometryRows I loc addr a).card ≤ 6 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp owner)
  have sub : I.eventSet.filter (fun z => loc (RequestQueue.partner I z).2 = loc p) ⊆ incident I p := by
    intro z hz
    obtain ⟨member,eq⟩ := Finset.mem_filter.mp hz
    have assigned := RequestQueue.partner_spec ok gp ex member
    exact Finset.mem_filter.mpr ⟨member,_,assigned,.inr (locInj assigned.1.2.1 (mem_upperChain.mp hp) eq)⟩
  exact Finset.card_image_le.trans ((Finset.card_le_card sub).trans (incident_card ok gp ex p))

/-- Executable pre-deletion step on the maintained index. It gets all
incident event rows from the removed public locator and its actual
successor. This applies directly to geometric memberships returned by
the previous edit. -/
theorem capture {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {loc : Point → ℕ} {addr : Tagged → ℕ} (locInj : Set.InjOn loc (upperVertices I.points))
    (rowInj : Set.InjOn addr I.eventSet) {h idx}
    (rep : Represents h idx (visibleHandles I loc) (geometryRows I loc addr))
    {pre post : List Point} {p : Point} (cut : I.visible=pre ++ p :: post)
    (s : WideMem) (hp : s.heap=place h idx) (ptr : s.reg 0=.ptr (loc p))
    (right : s.reg 3=Publish.encode loc post.head?) (null : s.reg 5=.nil) :
    let b := post.head?.map loc
    let ix := restIndex idx (loc p) b
    ∃ t xs ys, (parkBoth.code 5).Runs s t 8 s.size ∧ t.heap=place h ix ∧
      Represents h ix (visibleHandles I loc) (restRows (geometryRows I loc addr) (loc p) b) ∧
      t.reg 40=nextAt xs .nil ∧ t.reg 41=nextAt ys .nil ∧ Follows ix xs ∧ Follows ix ys ∧
      (xs++ys).Nodup ∧ xs.length+ys.length≤6 ∧
      (∀ z ∈ I.eventSet, addr z ∈ xs++ys ↔ z ∈ incident I p) ∧
      (xs++ys).toFinset = (incident I p).image addr := by
  let owners := visibleHandles I loc
  let b := post.head?.map loc
  have vp : p ∈ I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  have ma : loc p ∈ owners := List.mem_toFinset.mpr (List.mem_map_of_mem vp)
  have live {q} (mem : q ∈ post.head?) : q ∈ I.visible :=
    cut ▸ List.mem_append_right _ (.tail _ (List.mem_of_mem_head? mem))
  have owner {q} (mem : q ∈ post.head?) : loc q ∈ owners := List.mem_toFinset.mpr (List.mem_map_of_mem (live mem))
  have sep (j) (mem : j ∈ b) : j ∈ owners ∧ j ≠ loc p := by
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp mem
    refine ⟨owner hq,?_⟩
    intro eq
    have same := locInj (mem_upperChain.mp (live hq)) (mem_upperChain.mp vp) eq
    have ord := upperChain_increasing I.points
    change I.visible.Pairwise _ at ord
    rw [cut,List.pairwise_append] at ord
    exact ((List.pairwise_cons.mp ord.2.1).1 q (List.mem_of_mem_head? hq)).ne (congrArg Prod.fst same.symm)
  have port : s.reg 3=(b.map Word.ptr).getD .nil := by cases eq : post.head? <;> simpa [Publish.encode,b,eq] using right
  obtain ⟨t,run,heap,first,second,valid,keep,_⟩ := park_roots rep ma sep s hp ptr port null
  obtain ⟨xs,chain,nd,members⟩ := rep.lists (loc p) ma
  have bucket_spec {q z} (hq : q ∈ I.visible) (hz : z ∈ I.eventSet) :
      addr z ∈ geometryRows I loc addr (loc q) ↔ (RequestQueue.partner I z).2=q := by
    rw [geometry_mem]
    constructor
    · rintro ⟨w,m,eq,same⟩
      obtain rfl := rowInj m hz same
      exact locInj (RequestQueue.partner_spec ok gp ex hz).1.2.1 (mem_upperChain.mp hq) eq
    · intro eq
      exact ⟨z,hz,congrArg loc eq,rfl⟩
  obtain ⟨ys,head,links,nody,memy,allRows,apart⟩ :
      ∃ ys : List ℕ, t.reg 41=nextAt ys .nil ∧ Follows (restIndex idx (loc p) b) ys ∧ ys.Nodup ∧
        (∀ z ∈ I.eventSet, addr z ∈ ys ↔ post.head?=some (RequestQueue.partner I z).2) ∧
        (∀ i ∈ ys, ∃ z ∈ I.eventSet, addr z=i) ∧ (∀ i ∈ xs, ∀ j ∈ ys, i ≠ j) := by
    cases e : post.head? with
    | none =>
      refine ⟨[],by simpa [b,e,nextAt] using second,trivial,.nil,by simp,by simp,by simp⟩
    | some q =>
      obtain ⟨ys,cy,ny,eqs⟩ := rep.lists (loc q) (owner e)
      have hd : t.reg 41=idx (loc q) := by simpa [b,e] using second
      refine ⟨ys,hd.trans cy.1,cy.2.copy ?_,ny,?_,?_,?_⟩
      · intro i m
        simpa [b,e] using keep i (row_private rep (owner e) cy.1 cy.2 m)
      · intro z hz
        simpa only [←List.mem_toFinset,eqs,Option.some.injEq,eq_comm] using bucket_spec (live e) hz
      · intro i hi
        obtain ⟨z,issued,_,id⟩ := geometry_mem.mp (eqs ▸ List.mem_toFinset.mpr hi)
        exact ⟨z,issued,id⟩
      · intro i hx j hy same
        obtain rfl := same
        have locEq := rep.unique _ ma _ (owner e) i (members ▸ List.mem_toFinset.mpr hx) (eqs ▸ List.mem_toFinset.mpr hy)
        exact (sep (loc q) (by simp [b,e])).2 locEq.symm
  have joint := List.nodup_append.mpr ⟨nd,nody,apart⟩
  have labels (z) (hz : z ∈ I.eventSet) : addr z ∈ xs++ys ↔ z ∈ incident I p := by
    have assigned := RequestQueue.partner_spec ok gp ex hz
    have atX : addr z ∈ xs ↔ (RequestQueue.partner I z).2=p := by rw [←List.mem_toFinset,members,bucket_spec vp hz]
    rw [List.mem_append,atX,memy z hz,←successor cut assigned.1]
    constructor
    · intro hit
      exact Finset.mem_filter.mpr ⟨hz,_,assigned,hit.symm⟩
    · rintro inc
      obtain ⟨_,edge,a,hit⟩ := Finset.mem_filter.mp inc
      have eq := event_edge_unique upperVertex_x_injective a.1 assigned.1 z.tag a.2.1 assigned.2.1
      have same : edge=RequestQueue.partner I z := eq
      exact same ▸ hit.symm
  have exact_ : (xs++ys).toFinset=(incident I p).image addr := by
    ext i
    constructor
    · intro hi
      have path := List.mem_toFinset.mp hi
      have label : ∃ z ∈ I.eventSet, addr z=i := by
        rcases List.mem_append.mp path with one|two
        · obtain ⟨z,m,_,id⟩ := geometry_mem.mp (members ▸ List.mem_toFinset.mpr one)
          exact ⟨z,m,id⟩
        · exact allRows _ two
      obtain ⟨z,m,rfl⟩ := label
      exact Finset.mem_image.mpr ⟨z,(labels z m).mp path,rfl⟩
    · intro hi
      obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_toFinset.mpr ((labels z (Finset.mem_filter.mp m).1).mpr m)
  have n := (Finset.card_image_le (f := addr) (s := incident I p)).trans (incident_card ok gp ex p)
  rw [←exact_,List.toFinset_card_of_nodup joint,List.length_append] at n
  exact ⟨t,xs,ys,run,heap,valid,first.trans chain.1,head,chain.2.copy (fun i m => keep i (row_private rep ma chain.1 chain.2 m)),links,joint,n,labels,exact_⟩

end DCH.Merger.Physical.BridgeCode.EventIndex
