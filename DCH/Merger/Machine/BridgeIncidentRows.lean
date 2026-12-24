module

public import DCH.Merger.Machine.BridgeEventIndex

/-! The index on right endpoints suffices to recover every old request
at a deletion. Read the buckets on the removed handle and on its saved
successor. Their combined contents have at most six different tags. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def incident (I : Inputs) (p : Point) :=
  I.eventSet.filter fun z => ∃ e, Assigned I z e ∧ (e.1 = p ∨ e.2 = p)

/-- Drop the old event rows retired by the certificate repair, then add
the freshly emitted event rows. -/
theorem requests_incident (I J : Inputs) (p : Point) :
    requests I J p = (J.eventSet \ I.eventSet) ∪ (incident I p \ (I.eventSet \ J.eventSet)) := by
  ext z
  by_cases a : z ∈ I.eventSet <;> by_cases b : z ∈ J.eventSet <;> simp [requests,incident,a,b]

theorem incident_card {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) (p : Point) : (incident I p).card ≤ 6 := by
  have covers : incident I p ⊆ finiteIncident I p false ∪ finiteIncident I p true ∪ I.sideSet := by
    intro z h
    obtain ⟨issued,e,a,hit⟩ := Finset.mem_filter.mp h
    by_cases fin : z.tag = .finite
    · apply Finset.mem_union_left
      rcases hit with first | last
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨issued,fin,e,a,first⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨issued,fin,e,a,last⟩)
    · exact Finset.mem_union_right _ ((eventSet_spec ok gp ex).2 z issued fin)
  have all_ := (Finset.card_le_card covers).trans (Finset.card_union_le ..)
  have both := Finset.card_union_le (finiteIncident I p false) (finiteIncident I p true)
  have l := finiteIncident_card ok gp ex p false
  have r := finiteIncident_card ok gp ex p true
  have sides := sideSet_card I
  omega

theorem successor {I : Inputs} {pre post : List Point} {p l r : Point}
    (cut : I.visible = pre ++ p :: post) (edge : Adjacent (upperVertices I.points) l r) :
    l = p ↔ post.head? = some r := by
  constructor
  · intro same
    subst l
    obtain ⟨a,b,eq⟩ := adjacent_cut edge
    have order := upperChain_increasing I.points
    change I.visible.Pairwise _ at order
    rw [cut,List.pairwise_append] at order
    have before : p ∉ pre := fun h => lt_irrefl _ (order.2.2 p h p List.mem_cons_self)
    have after_ : p ∉ post := fun h => lt_irrefl _ ((List.pairwise_cons.mp order.2.1).1 p h)
    rw [((List.append_cons_inj_of_notMem before after_).mp (cut.symm.trans eq)).2.2]
    rfl
  · intro hd
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp hd
    have cut' : I.visible = (pre ++ [p]) ++ r :: rest := by simpa using cut
    have near : Adjacent (upperVertices I.points) p r := (prev_iff cut').mp (by simp)
    exact Option.some.inj (Publish.previous_unique (p := r) (a := some l) (b := some p) upperVertex_x_injective edge near)

theorem event_col {h : Storage} {rows : List (ℕ × Tagged)} {rev : Bool}
    (s : Incidence.Stream h (EventPacket.slots rev rows)) {q} (hq : q ∈ rows) :
    read h q.1 0 = some (.scalar (coord rev q.2.point.1)) := by
  induction rows with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hq with rfl | mem
    · exact s.1
    · exact ih s.2.2 mem

theorem labels_nodup {I : Inputs} {h : Storage} {out : List ℕ} (tab : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ((tab.outgoing ++ tab.incoming).map Prod.snd).Nodup := by
  have dir (rev : Bool) : ((if rev then tab.incoming else tab.outgoing).map Prod.snd) =
      EventLinks.direction (UpperChain I.left.toFinset) (UpperChain I.right.toFinset) rev := by
    rw [←ok.1,←ok.2];cases rev <;> first | exact tab.leftOrder | exact tab.rightOrder
  rw [List.map_append,List.nodup_append]
  refine ⟨dir false ▸ direction_nodup gp ex false,dir true ▸ direction_nodup gp ex true,?_⟩
  intro z hz w hw eq
  subst w
  have f := ((direction_spec gp ex false).1 z).mp (dir false ▸ hz)
  have b := ((direction_spec gp ex true).1 z).mp (dir true ▸ hw)
  simp_all

/-- In the index built by `build_tables`, the two physical lists
on the old adjacent handles select exactly the old incident labels.
Together they contain at most six distinct labels. -/
theorem indexed_incident {I : Inputs} {h : Storage} {out : List ℕ} (tab : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (base : ∀ p ∈ I.visible, ∃ i, read h (tab.routing.loc p) 0 = some (.ptr i))
    {p pre post} (cut : I.visible = pre ++ p :: post) :
    let cs := tab.outgoing ++ tab.incoming
    let dest := fun z => tab.routing.loc (RequestQueue.partner I z).2
    let idx := extendIndex (fun _ => .nil) dest cs
    ∃ xs ys : List ℕ,
      idx (tab.routing.loc p) = nextAt xs .nil ∧ Follows idx xs ∧
      (∀ q ∈ post.head?, idx (tab.routing.loc q) = nextAt ys .nil) ∧ Follows idx ys ∧
      (post.head? = none → ys = []) ∧ xs.length + ys.length ≤ 6 ∧
      ∀ z, z ∈ incident I p ↔ ∃ i ∈ xs ++ ys, (i,z) ∈ cs := by
  let cs := tab.outgoing ++ tab.incoming
  let loc := tab.routing.loc
  let dest := fun z => loc (RequestQueue.partner I z).2
  let idx := extendIndex (fun _ => .nil) dest cs
  have pv : p ∈ I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  have succV {q} (hq : q ∈ post.head?) : q ∈ I.visible :=
    cut ▸ List.mem_append_right _ (.tail _ (List.mem_of_mem_head? hq))
  have issued (z : Tagged) : z ∈ cs.map Prod.snd ↔ z ∈ I.eventSet := by
    rw [← tab.labels_eq]
    simp [cs,CreationTables.labels,or_comm]
  have typed {q} (m : q ∈ cs) : Assigned I q.2 (RequestQueue.partner I q.2) :=
    RequestQueue.partner_spec ok gp ex ((issued _).mp (List.mem_map_of_mem m))
  have off {x} (hx : x ∈ I.visible) : loc x ∉ cs.map Prod.fst := by
    rintro mem
    obtain ⟨⟨a,z⟩,hm,id⟩ := List.mem_map.mp mem
    obtain ⟨i,rd⟩ := base x hx
    change read h (loc x) 0 = some (.ptr i) at rd
    rcases List.mem_append.mp hm with f | b
    · have col := event_col tab.forwardStream f
      rw [← id] at rd
      simp_all [loc]
    · have col := event_col tab.backwardStream b
      rw [← id] at rd
      simp_all [loc]
  have apart : ∀ q ∈ cs, dest q.2 ∉ cs.map Prod.fst := fun q h => off (mem_upperChain.mpr (typed h).1.2.1)
  let atKey := fun x => bucket cs dest (loc x)
  have link {x} (hx : x ∈ I.visible) : idx (loc x) = nextAt (atKey x) .nil ∧ Follows idx (atKey x) :=
    bucket_links cs dest (loc x) tab.distinctRows (off hx) apart
  let ys := post.head?.elim [] atKey
  have inside {x i z} (hx : x ∈ I.visible) (m : (i,z) ∈ cs) : i ∈ atKey x ↔ (RequestQueue.partner I z).2 = x := by
    change i ∈ ((cs.filter _).map Prod.fst).reverse ↔ _
    simp only [List.mem_reverse,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨q,⟨mem,eq⟩,val⟩
      have same : q = (i,z) := List.inj_on_of_nodup_map tab.distinctRows mem m val
      subst q
      exact tab.routing.injective (typed m).1.2.1 (mem_upperChain.mp hx) eq
    · intro eq
      exact ⟨(i,z),⟨m,congrArg loc eq⟩,rfl⟩
  have yMem {i z} (m : (i,z) ∈ cs) : i ∈ ys ↔ post.head? = some (RequestQueue.partner I z).2 := by
    cases eq : post.head? with
    | none => simp [ys,eq]
    | some g => simp [ys,eq,inside (succV eq) m,eq_comm]
  have labels {i z} (m : (i,z) ∈ cs) : i ∈ atKey p ++ ys ↔ z ∈ incident I p := by
    let e := RequestQueue.partner I z
    have a : Assigned I z e := typed m
    have tag : z ∈ I.eventSet := (issued z).mp (List.mem_map_of_mem m)
    rw [List.mem_append,inside pv m,yMem m,← successor cut a.1]
    constructor
    · intro hits
      exact Finset.mem_filter.mpr ⟨tag,e,a,hits.symm⟩
    · rintro h
      obtain ⟨_,w,aw,hit⟩ := Finset.mem_filter.mp h
      have eq : w = e := event_edge_unique upperVertex_x_injective aw.1 a.1 z.tag aw.2.1 a.2.1
      rw [eq] at hit
      exact hit.symm
  have belongs : ∀ i ∈ atKey p ++ ys, i ∈ cs.map Prod.fst := by
    intro i hi
    rcases List.mem_append.mp hi with f | b
    · exact bucket_sub cs dest (loc p) f
    · cases eq : post.head? with
      | none => simp [ys,eq] at b
      | some g => exact bucket_sub cs dest (loc g) (by simpa [ys,eq] using b)
  have uniqLabels := labels_nodup tab ok gp ex
  have count {x} : (atKey x).Nodup := List.nodup_reverse.mpr (((List.filter_sublist ..).map Prod.fst).nodup tab.distinctRows)
  have nd : (atKey p ++ ys).Nodup := by
    cases eq : post.head? with
    | none => simpa [ys,eq] using (count (x := p))
    | some g =>
      have ne : p ≠ g := by
        have ord := upperChain_increasing I.points
        change I.visible.Pairwise _ at ord
        rw [cut,List.pairwise_append] at ord
        exact fun e => ((List.pairwise_cons.mp ord.2.1).1 g (List.mem_of_head? eq)).ne (congrArg Prod.fst e)
      rw [List.nodup_append]
      refine ⟨count,by simpa [ys,eq] using (count (x := g)),?_⟩
      rintro i l j r rfl
      obtain ⟨⟨a,z⟩,m,id⟩ := List.mem_map.mp (bucket_sub cs dest (loc p) l)
      subst i
      exact ne (((inside pv m).mp l).symm.trans ((inside (succV eq) m).mp (by simpa [ys,eq] using r)))
  let found := cs.filter (fun a => a.1 ∈ atKey p ++ ys)
  have covered : (atKey p ++ ys).toFinset ⊆ (found.map Prod.fst).toFinset := by
    intro i hi
    obtain ⟨⟨a,z⟩,m,eq⟩ := List.mem_map.mp (belongs i (List.mem_toFinset.mp hi))
    change a = i at eq
    subst a
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,z),List.mem_filter.mpr ⟨m,decide_eq_true (List.mem_toFinset.mp hi)⟩,rfl⟩)
  have subset_ : (found.map Prod.snd).toFinset ⊆ incident I p := by
    intro z hz
    obtain ⟨⟨i,_⟩,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨mem,hit⟩ := List.mem_filter.mp m
    exact (labels mem).mp (of_decide_eq_true hit)
  have len := (Finset.card_le_card covered).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup nd,List.length_append,List.length_map] at len
  have ndf : (found.map Prod.snd).Nodup := ((List.filter_sublist ..).map Prod.snd).nodup uniqLabels
  have bound := Finset.card_le_card subset_
  rw [List.toFinset_card_of_nodup ndf,List.length_map] at bound
  refine ⟨atKey p,ys,(link pv).1,(link pv).2,?_,?_,?_,len.trans (bound.trans (incident_card ok gp ex p)),?_⟩
  · intro q hq
    change post.head? = some q at hq
    simpa [ys,hq] using (link (succV hq)).1
  · cases eq : post.head? with
    | none => simp [ys,eq,Follows]
    | some q => simpa [ys,eq] using (link (succV eq)).2
  · intro no; simp [ys,no]
  · intro z
    constructor
    · intro inc
      obtain ⟨⟨i,w⟩,m,rfl⟩ := List.mem_map.mp ((issued z).mpr (Finset.mem_filter.mp inc).1)
      exact ⟨i,(labels m).mpr inc,m⟩
    · rintro ⟨i,hit,mem⟩
      exact (labels mem).mp hit

/-- Read the reverse-list heads into registers 40 and 41. Register 3 holds
the public successor saved before the deletion, or nil at the right end. -/
def readHeads : WideCode := .seq (load 0 9 40)
  (.branch (.equal 3 5) (assign (.clear 41)) (load 3 9 41))

theorem incident_heads {I : Inputs} {h : Storage} {out : List ℕ} (tab : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (base : ∀ p ∈ I.visible, ∃ i, read h (tab.routing.loc p) 0 = some (.ptr i))
    {p pre post} (cut : I.visible = pre ++ p :: post) (s : WideMem)
    (built : s.heap = place h (extendIndex (fun _ => .nil)
      (fun z => tab.routing.loc (RequestQueue.partner I z).2) (tab.outgoing ++ tab.incoming)))
    (cur : s.reg 0 = .ptr (tab.routing.loc p)) (right : s.reg 3 = Publish.encode tab.routing.loc post.head?)
    (nil_ : s.reg 5 = .nil) :
    let cs := tab.outgoing ++ tab.incoming
    let idx := extendIndex (fun _ => .nil) (fun z => tab.routing.loc (RequestQueue.partner I z).2) cs
    ∃ t xs ys, (readHeads.code 5).Runs s t 4 s.size ∧ t.heap = s.heap ∧
      t.reg 40 = nextAt xs .nil ∧ t.reg 41 = nextAt ys .nil ∧ Follows idx xs ∧ Follows idx ys ∧
      xs.length + ys.length ≤ 6 ∧ ∀ z, z ∈ incident I p ↔ ∃ i ∈ xs ++ ys, (i,z) ∈ cs := by
  let loc := tab.routing.loc
  let idx := extendIndex (fun _ => .nil) (fun z => loc (RequestQueue.partner I z).2) (tab.outgoing ++ tab.incoming)
  obtain ⟨xs,ys,first,xsOk,second,ysOk,empty,small,cover⟩ := indexed_incident tab ok gp ex base cut
  have live {x : Point} (hx : x ∈ I.visible) : loc x ∈ h.keys := by
    obtain ⟨i,rd⟩ := base x hx
    obtain ⟨_,lk,_⟩ := fetch rd
    exact Finmap.mem_of_lookup_eq_some lk
  let u := s.put 40 (idx (loc p))
  let t := u.put 41 (nextAt ys .nil)
  have one : (load 0 9 40 : WideCode).exec s = some u := readIndex built cur
    (live (cut ▸ List.mem_append_right _ List.mem_cons_self))
  have nilU : u.reg 5 = .nil := nil_
  have exec : readHeads.exec s = some t := by
    cases eq : post.head? with
    | none =>
      have no : u.reg 3 = .nil := by simpa [u,Store.put,Publish.encode,eq] using right
      simp [readHeads,Script.exec,one,Comparison.target,no,nilU,assign,Atom.exec,Assignment.eval,t,empty eq,nextAt]
    | some x =>
      have yes : u.reg 3 = .ptr (loc x) := by simpa [u,loc,Store.put,Publish.encode,eq] using right
      have mem : x ∈ I.visible := cut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? eq))
      have two : (load 3 9 41 : WideCode).exec u = some (u.put 41 (idx (loc x))) := readIndex (s := u) (dst := 41) built yes (live mem)
      have hd : idx (loc x) = nextAt ys .nil := second x eq
      simp [readHeads,Script.exec,one,Comparison.target,yes,nilU,two,hd,t]
  exact ⟨t,xs,ys,(Script.sound _ 5 exec).1,rfl,first,rfl,xsOk,ysOk,small,cover⟩

end DCH.Merger.Physical.BridgeCode.EventIndex
