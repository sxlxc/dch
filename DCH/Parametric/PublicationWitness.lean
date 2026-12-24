module

public import DCH.Parametric.PlacementHistory
public import DCH.Parametric.SecondaryJournal

/-! Link a complete catalog exchange to the witness account. A rank
carry incurs no forced removals. The entering singleton cannot already
occupy a retained secondary slot. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical

def Tracks {h V E g} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V) (vs : List (View h))
    (w : Population) := ∃ A, Sound hp point g A s ∧ Maintenance.Published s A tag (payloads vs) ∧ Agrees w vs tag s A

theorem view_arc {h} (v : View h) (r : Payload) (m : r ∈ v.payloads) (a : Arc) (n : a ∈ r.arcs) :
    a.point∈UpperChain v.lines := by
  let part := v.part
  obtain ⟨rows,good,_⟩ := describe_ok [] [] part.chunks v.lines (by simpa using part.sequence.symm)
    (fun c m => List.ne_nil_of_length_pos (part.packed c m).1)
  have here : r.chunk.lines∈part.chunks := rows ▸ List.mem_map_of_mem m
  have inner : a.point∈r.chunk.lines := (good r m).lines ▸ List.mem_map_of_mem n
  exact part.sequence ▸ List.mem_flatten.mpr ⟨_,here,inner⟩

theorem ids_in_pool {h point tag pool} {rs : List (View h)} (allowed : Admits point tag pool rs) :
    ∀ i∈reportHandles tag (payloads rs),i∈pool := by
  intro i m
  obtain ⟨p,mem,eq⟩ := frame_member m
  obtain ⟨v,mv,pv⟩ := mem_covered.mp mem
  exact eq ▸ (allowed v mv p pv).2

theorem Agrees.resident {h V w tag A} {s : Mutable V} {vs : List (View h)} (a : Agrees w vs tag s A)
    (p : Point) (m : p ∈ covered vs) (resident : s.db.links.actual.owner (tag p)≠none) : p∈w.retained := by
  rw [a.kept]; change p∈held ((family vs).biUnion id) tag s; rw [family_cover]
  exact mem_filter.mpr ⟨m,resident⟩

theorem merge_witness {V E g h} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (arity : 2≤g) (pos : 0<h) (pool : Finset ℕ) (inj : Set.InjOn point pool)
    (src rest : List (View h)) (v : View h) (rank : ℕ) (eq : v.lines=covered src)
    (sep : separate (src++rest)) (nextSep : separate (v::rest))
    (ad : Admits point tag pool (src++rest)) (ad' : Admits point tag pool (v::rest))
    (stage : Stage g hp point tag s pool (payloads (src++rest))) (w : Population)
    (agree : Tracks (g:=g) hp point tag s (src++rest) w) :
    let gone := reportHandles tag (payloads src)
    let out := (transact hp point tag g s gone v.payloads).ret
    let c := Change.join (family src) rank
    tested hp point tag g s gone v.payloads=[] ∧
      ∃ keep spans, SpanLegal w [c,.place keep spans] ∧
        Tracks (g:=g) hp point tag out (v::rest) ((w.after c).after (.place keep spans)) := by
  let rows := src++rest
  let gone := reportHandles tag (payloads src)
  let next := v::rest
  let out := (transact hp point tag g s gone v.payloads).ret
  let c := Change.join (family src) rank
  obtain ⟨A,sound,pub,ok⟩ := agree
  have chosen : family src⊆family rows := by change family src⊆family (src++rest);rw [family_append];exact subset_union_left
  have pre := ids_in_pool (ad.part (fun _ m => List.mem_append_left _ m))
  have allow := view_allow v tag pool (fun p m => (ad' v List.mem_cons_self p m).2)
  have same : v.lines=(family src).biUnion id := eq.trans (family_cover src).symm
  have unique : (reportHandles tag v.payloads).Nodup := by
    have both := frame_nodup nextSep tag point ad'.inverse
    change (reportHandles tag (v.payloads++payloads rest)).Nodup at both
    rw [handles_append] at both
    exact (List.nodup_append.mp both).1
  have zero := forced_join_zero arity hp point tag s sound pool stage.scope inj (family rows) (viewParts pos rows sep)
    (activity_published pos sep pub) (family src) chosen gone v.payloads pre allow (same ▸ view_good v) unique (same ▸ view_arc v)
  have done := stage_exchange arity hp point tag s pool inj rest src [v] stage sep nextSep ad ad'
  rw [show payloads [v]=v.payloads from List.append_nil _] at done
  obtain ⟨B,valid,posted⟩ := done.valid
  change Sound hp point g B out at valid
  change Maintenance.Published out B tag (payloads next) at posted
  let placed := snapshot next tag out B
  have univ : covered next=covered rows := by change covered (v::rest)=covered (src++rest);rw [covered_cons,eq,covered_append]
  have oldMembership (C) (m : C∈family next) (p) (inc : p∈C) : p∈covered rows := by
    rw [←univ,←family_cover]; exact mem_biUnion.mpr ⟨_,m,inc⟩
  have post := placement hp arity pos A sound pool stage.scope inj gone v.payloads pre allow next nextSep ad'.inverse
    (fun r m => List.mem_flatMap.mpr ⟨v,List.mem_cons_self,m⟩) (w.after c) (join_blocks ok sep v eq rank)
    (fun C m p inc _ resident => ⟨ok.resident p (oldMembership C m p inc) resident,by change w.span p⊆_;rw [ok.spans];rfl⟩) B posted
  exact ⟨zero,placed.retained,placed.span,⟨ok.join pos sep pub _ chosen rank,post.1,trivial⟩,B,valid,posted,post.2⟩


theorem singleton_witness {V E g h} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (arity : 2≤g) (pos : 0<h) (pool : Finset ℕ) (inj : Set.InjOn point pool)
    (vs : List (View h)) (v : View h) (p : Point) (eq : v.lines={p}) (fresh : p∉covered vs)
    (resident : s.Within ((covered vs).image tag)) (sep : separate vs) (nextSep : separate (v::vs))
    (ad : Admits point tag pool (v::vs))
    (stage : Stage g hp point tag s pool (payloads vs)) (w : Population)
    (agree : Tracks (g:=g) hp point tag s vs w) :
    let out := (transact hp point tag g s [] v.payloads).ret
    tested hp point tag g s [] v.payloads=[] ∧
      ∃ keep spans, SpanLegal w [.singleton p,.place keep spans] ∧
        Tracks (g:=g) hp point tag out (v::vs) ((w.after (.singleton p)).after (.place keep spans)) := by
  obtain ⟨A,sound,pub,ok⟩ := agree
  let out := (transact hp point tag g s [] v.payloads).ret
  let next := v::vs
  have allow := view_allow v tag pool (fun x m => (ad v List.mem_cons_self x m).2)
  have both := frame_nodup nextSep tag point ad.inverse
  change (reportHandles tag (v.payloads++payloads vs)).Nodup at both
  rw [handles_append] at both
  have one (x) (r) (m : r∈v.payloads) (a : Arc) (ha : a∈r.arcs) (id : a.point=x) : x=p := by
    have line := view_arc v r m a ha
    simpa only [id,eq,single_chain,List.mem_singleton] using line
  have absent : s.db.links.actual.owner (tag p)=none := by
    by_contra present; obtain ⟨u,atU⟩ := Option.ne_none_iff_exists'.mp present
    obtain ⟨x,m,same⟩ := mem_image.mp (resident _ u atU)
    have inc : x∈covered next := mem_covered.mpr (by obtain ⟨t,mt,xt⟩ := mem_covered.mp m;exact ⟨t,List.mem_cons_of_mem _ mt,xt⟩)
    have pInc : p∈covered next := mem_covered.mpr ⟨v,List.mem_cons_self,eq ▸ mem_singleton_self _⟩
    have xeq : x=p := (ad.inverse x inc).symm.trans ((congrArg point same).trans (ad.inverse p pInc))
    exact fresh (xeq ▸ m)
  have zero : tested hp point tag g s [] v.payloads=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro i hi
    obtain ⟨r,hr,a,ha,id,res,_⟩ := (traced_failures arity hp point tag s sound pool stage.scope inj [] v.payloads
      (by simp) allow v.lines (view_good v) (List.nodup_append.mp both).1).2 i hi
    exact res (id ▸ one a.point r hr a ha rfl ▸ absent)
  have done := stage_exchange arity hp point tag s pool inj vs [] [v] stage sep nextSep
    (ad.part (fun _ m => List.mem_cons_of_mem _ m)) ad
  rw [show payloads [v]=v.payloads from List.append_nil _] at done
  obtain ⟨B,valid,posted⟩ := done.valid
  change Maintenance.Published out B tag (payloads next) at posted
  let placed := snapshot next tag out B
  have before (C) (hc : C∈family next) (x) (inc : x∈C) (off : x∉vertexFinset C)
      (res : s.db.links.actual.owner (tag x)≠none) :
      x∈(w.after (.singleton p)).retained ∧ (w.after (.singleton p)).span x⊆pledge s A (tag x) := by
    obtain ⟨_,t,mt,e⟩ := mem_family.mp hc
    rcases List.mem_cons.mp mt with rfl|old
    · have ce := e.symm.trans eq
      have xp := mem_singleton.mp (ce ▸ inc)
      apply False.elim; apply off; rw [ce,xp]
      exact mem_vertexFinset.mpr (mem_upperChain.mp (by rw [single_chain];exact List.mem_singleton_self _))
    · have live : x∈covered vs := mem_covered.mpr ⟨_,old,e ▸ inc⟩
      have ne : x≠p := fun f => fresh (f ▸ live)
      exact ⟨mem_insert_of_mem (ok.resident _ live res),by change Function.update w.span p Set.univ x⊆_;rw [Function.update_of_ne ne,ok.spans];rfl⟩
  have post := placement hp arity pos A sound pool stage.scope inj [] v.payloads (by simp) allow next nextSep ad.inverse
    (fun r m => List.mem_flatMap.mpr ⟨v,List.mem_cons_self,m⟩) (w.after (.singleton p))
    (singleton_blocks ok v p eq) before B posted
  exact ⟨zero,placed.retained,placed.span,⟨trivial,post.1,trivial⟩,B,valid,posted,post.2⟩

end DCH.Parametric.Outer.Catalog
