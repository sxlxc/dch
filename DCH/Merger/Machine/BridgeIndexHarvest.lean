module

public import DCH.Merger.Machine.CertificateIndexCall

/-! Parking after the certificate delta has already been retired gives
the still-genuine incident events directly, without a second membership
test or a duplicate event in the work queues. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

theorem park_lists {h idx owners rows} (rep : Represents h idx owners rows) {a : ℕ} {b : Option ℕ}
    (ma : a∈owners) (mb : ∀ j∈b, j∈owners ∧ j≠a)
    (s : WideMem) (hp : s.heap=place h idx) (pos : s.reg 0=.ptr a) (right : s.reg 3=(b.map Word.ptr).getD .nil) (null : s.reg 5=.nil) :
    ∃ t xs ys, (parkBoth.code 5).Runs s t 8 s.size ∧ t.heap=place h (restIndex idx a b) ∧
      Represents h (restIndex idx a b) owners (restRows rows a b) ∧ t.reg 40=nextAt xs .nil ∧ t.reg 41=nextAt ys .nil ∧
      Follows (restIndex idx a b) xs ∧ Follows (restIndex idx a b) ys ∧ (xs++ys).Nodup ∧
      (xs++ys).toFinset=rows a ∪ b.elim ∅ rows ∧ t.reg 20=s.reg 20 := by
  obtain ⟨t,run,heap,hdL,hdR,valid,keep,regs⟩ := park_roots rep ma mb s hp pos right null
  obtain ⟨xs,lhs,nd,labels⟩ := rep.lists a ma
  have left := lhs.2.copy (fun i m => keep i (row_private rep ma lhs.1 lhs.2 m))
  cases b with
  | none =>
    exact ⟨t,xs,[],run,heap,valid,hdL.trans lhs.1,hdR,left,trivial,by simpa using nd,by simp [labels],regs 20 (by decide) (by decide)⟩
  | some j =>
    obtain ⟨owner,ne⟩ := mb j rfl
    obtain ⟨ys,rhs,nd',labels'⟩ := rep.lists j owner
    have apart (i) (mi : i∈xs) (k) (mk : k∈ys) (eq : i=k) : False :=
      ne (rep.unique j owner a ma k (labels' ▸ List.mem_toFinset.mpr mk) (labels ▸ List.mem_toFinset.mpr (eq ▸ mi)))
    exact ⟨t,xs,ys,run,heap,valid,hdL.trans lhs.1,hdR.trans rhs.1,left,
      rhs.2.copy (fun i m => keep i (row_private rep owner rhs.1 rhs.2 m)),List.nodup_append.mpr ⟨nd,nd',apart⟩,
      by simp [labels,labels'],regs 20 (by decide) (by decide)⟩

theorem pivot_ports {I : Inputs} {p : Point} {pre post} (cut : I.visible=pre++p::post) (loc : Point→ℕ)
    (uniq : Set.InjOn loc (upperVertices I.points)) :
    loc p∈visibleHandles I loc ∧ ∀ j∈post.head?.map loc, j∈visibleHandles I loc ∧ j≠loc p := by
  have vp : p∈I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem vp),?_⟩
  intro j m
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp m
  have live : q∈I.visible := cut ▸ List.mem_append_right _ (.tail _ (List.mem_of_mem_head? hq))
  refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem live),?_⟩
  intro eq
  have ord := upperChain_increasing I.points
  change I.visible.Pairwise _ at ord
  rw [cut,List.pairwise_append] at ord
  exact ((List.pairwise_cons.mp ord.2.1).1 q (List.mem_of_mem_head? hq)).ne
    (congrArg Prod.fst (uniq (mem_upperChain.mp live) (mem_upperChain.mp vp) eq).symm)

theorem incident_buckets {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (loc : Point→ℕ) (uniq : Set.InjOn loc (upperVertices I.points)) (addr : Tagged→ℕ) {p pre post} (cut : I.visible=pre++p::post) :
    geometryRows I loc addr (loc p) ∪ (post.head?.map loc).elim ∅ (geometryRows I loc addr) = (incident I p).image addr := by
  let g := geometryRows I loc addr
  have branch (i) : i∈(post.head?.map loc).elim ∅ g ↔ ∃ z∈I.eventSet, post.head?=some (RequestQueue.partner I z).2 ∧ addr z=i := by
    cases e : post.head? with
    | none => simp
    | some q =>
      have live : q∈I.visible := cut ▸ List.mem_append_right _ (.tail _ (List.mem_of_mem_head? e))
      simp only [Option.map_some,Option.elim_some,g,geometry_mem,Option.some.injEq]
      exact exists_congr (fun z => and_congr_right (fun hz => and_congr_left (fun _ => ⟨fun eq => (uniq
        (RequestQueue.partner_spec ok gp ex hz).1.2.1 (mem_upperChain.mp live) eq).symm,fun eq => congrArg loc eq.symm⟩)))
  have inc (z) (hz : z∈I.eventSet) : z∈incident I p ↔ (RequestQueue.partner I z).2=p ∨ post.head?=some (RequestQueue.partner I z).2 := by
    have edge := RequestQueue.partner_spec ok gp ex hz
    rw [←successor cut edge.1]
    constructor
    · rintro h
      obtain ⟨_,e,cert,hit⟩ := Finset.mem_filter.mp h
      have same : e=RequestQueue.partner I z := event_edge_unique upperVertex_x_injective cert.1 edge.1 z.tag cert.2.1 edge.2.1
      exact same ▸ hit.symm
    · exact fun h => Finset.mem_filter.mpr ⟨hz,_,edge,h.symm⟩
  have active : p∈I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  ext i
  rw [Finset.mem_union,geometry_mem,branch,Finset.mem_image]
  constructor
  · rintro (⟨z,m,eq,id⟩|⟨z,m,eq,id⟩)
    · exact ⟨z,(inc z m).mpr (.inl (uniq (RequestQueue.partner_spec ok gp ex m).1.2.1 (mem_upperChain.mp active) eq)),id⟩
    · exact ⟨z,(inc z m).mpr (.inr eq),id⟩
  · rintro ⟨z,h,id⟩
    have m := (Finset.mem_filter.mp h).1
    rcases (inc z m).mp h with eq|eq
    · exact .inl ⟨z,m,congrArg loc eq,id⟩
    · exact .inr ⟨z,m,eq,id⟩

end DCH.Merger.Physical.BridgeCode.EventIndex
