module

public import DCH.Parametric.CarryWitness

/-! A deleted primary element either triggers a physical patch to one
block or is already hidden. Afterwards the externally deleted ticket
is removed from any retained secondary residence. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical

theorem erase_blocks {h V} {w : Population} {rest : List (View h)} {tag : Point→ℕ} {s : Mutable V} {A}
    (old fresh : View h) (p : Point) (live : p∈old.lines) (same : fresh.lines=old.lines.erase p)
    (sep : separate (old::rest)) (ok : Agrees w (old::rest) tag s A) :
    (w.after (.erase old.lines p)).blocks.erase ∅=family (fresh::rest) := by
  ext B; by_cases e : B=∅
  · simp [e,family]
  have ne : B≠∅ := e
  have initial : B∈w.blocks ↔ B=old.lines ∨ ∃ v∈rest,v.lines=B := by
    simpa [mem_family,and_iff_right (nonempty_iff_ne_empty.mpr ne),ne,eq_comm (a:=old.lines) (b:=B)] using Iff.of_eq (congrArg (B∈·) ok.blocks)
  have no (v) (m : v∈rest) : v.lines≠old.lines := fun eq => disjoint_left.mp ((List.pairwise_cons.mp sep).1 v m) live (eq ▸ live)
  have avoid : (∃ v∈rest,v.lines=B) → B≠old.lines := by
    rintro ⟨v,m,rfl⟩;exact no v m
  simp only [Population.after,mem_erase,mem_insert,and_iff_right ne,initial]
  rw [mem_family,and_iff_right (nonempty_iff_ne_empty.mpr ne)]
  simp only [List.mem_cons,exists_eq_or_imp,same,eq_comm (a:=old.lines.erase p) (b:=B)]
  exact or_congr_right ⟨fun ⟨n,m⟩ => m.resolve_left n,fun m => ⟨avoid m,.inr m⟩⟩

theorem erase_covered {h} {rest : List (View h)} {old fresh : View h} {p : Point} (inside : p∈old.lines)
    (eq : fresh.lines=old.lines.erase p) (sep : separate (old::rest)) :
    covered (fresh::rest)=(covered (old::rest)).erase p := by
  have outside : p∉covered rest := by
    rintro m; obtain ⟨v,hv,inV⟩ := mem_covered.mp m
    exact disjoint_left.mp ((List.pairwise_cons.mp sep).1 _ hv) inside inV
  rw [covered_cons,eq,covered_cons]
  ext x; simp only [mem_union,mem_erase]; by_cases e : x=p <;> aesop

theorem Agrees.perm {h V} {w : Population} {xs ys : List (View h)} {tag : Point→ℕ} {s : Mutable V} {A}
    (ok : Agrees w xs tag s A) (perm : xs.Perm ys) : Agrees w ys tag s A := by
  have eq : family xs=family ys := by
    ext B; simp only [mem_family]; exact and_congr_right (fun _ => exists_congr (fun v => and_congr_left (fun _ => perm.mem_iff)))
  exact ⟨ok.blocks.trans eq,by simpa only [snapshot,eq] using ok.kept,by simpa only [snapshot,eq] using ok.spans⟩

theorem Tracks.perm {h V E g w point tag} {hp : VerticalHeap V E} {s : Mutable V} {xs ys : List (View h)}
    (ok : Tracks (g:=g) hp point tag s xs w) (perm : xs.Perm ys) : Tracks (g:=g) hp point tag s ys w := by
  obtain ⟨A,v,pub,agree⟩ := ok
  exact ⟨A,v,pub.congr (fun _ => (perm.flatMap_right View.payloads).mem_iff),agree.perm perm⟩

theorem discard_witness {h V E g} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (vs : List (View h)) (i : ℕ) (missing : ∀ p∈covered vs,tag p≠i) (w : Population)
    (ok : Tracks (g:=g) hp point tag s vs w) :
    let out := (discard hp point s i).ret
    ∃ keep spans, PopulationGeometry w (.place keep spans) ∧ Tracks (g:=g) hp point tag out vs (w.after (.place keep spans)) := by
  obtain ⟨A,valid,pub,agree⟩ := ok
  let out := (discard hp point s i).ret
  have off : i∉reportHandles tag (payloads vs) := by
    intro m; obtain ⟨p,live,e⟩ := frame_member m;exact missing _ live e
  have hidden : s.db.links.canonical.owner i=none := by
    by_contra ne;obtain ⟨u,atU⟩ := Option.ne_none_iff_exists'.mp ne
    exact off (mem_reportHandles.mpr ⟨(s.bounds i,A i),(pub i _).mp (by simp [readRecord,atU])⟩)
  obtain ⟨sound,canon,actual⟩ := discard_sound hp point s valid i hidden
  have posted : Maintenance.Published out A tag (payloads vs) := by
    intro k q; unfold readRecord;rw [canon];exact pub k q
  let next := snapshot vs tag out A
  refine ⟨next.retained,next.span,?_,A,sound,posted,⟨agree.blocks,rfl,rfl⟩⟩
  intro B hB p hid
  have held := (mem_inter.mp (mem_sdiff.mp hid).1).2
  change p∈Maintenance.held ((family vs).biUnion id) tag out at held
  rw [family_cover] at held
  obtain ⟨m,res⟩ := mem_filter.mp held
  have diff := missing _ m
  change out.db.links.actual.owner=Function.update s.db.links.actual.owner i none at actual
  rw [actual,Function.update_of_ne diff] at res
  refine ⟨agree.resident _ m res,?_⟩
  rw [agree.spans]; change pledge s A (tag p)⊆pledge out A (tag p)
  change out.db.links.canonical=s.db.links.canonical at canon
  simp only [pledge,canon,Mutable.span,actual,Function.update_of_ne diff];rfl


theorem patch_witness {h V E g} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (pos : 0<h) (arity : 2≤g) (pool : Finset ℕ) (inj : Set.InjOn point pool)
    (old fresh : View h) (rest : List (View h)) (p : Point) (live : p∈old.lines) (same : fresh.lines=old.lines.erase p)
    (sep : separate (old::rest)) (sep' : separate (fresh::rest)) (ids : Admits point tag pool (old::rest))
    (ids' : Admits point tag pool (fresh::rest)) (stage : Stage g hp point tag s pool (payloads (old::rest)))
    (frame retired born : List Payload) (pre : (payloads (old::rest)).Perm (frame++retired))
    (post : (payloads (fresh::rest)).Perm (frame++born)) (issued : ∀ r∈born,r∈fresh.payloads)
    (w : Population) (agree : Tracks (g:=g) hp point tag s (old::rest) w) :
    let gone := reportHandles tag retired
    let out := (transact hp point tag g s gone born).ret
    let c := Change.erase old.lines p
    (tested hp point tag g s gone born).length≤(resurfacingMoves old.lines w.retained p w.span).length+2 ∧
      ∃ keep spans, PopulationGeometry (w.after c) (.place keep spans) ∧
        Tracks (g:=g) hp point tag out (fresh::rest) ((w.after c).after (.place keep spans)) := by
  let rows := old::rest
  let next := fresh::rest
  let gone := reportHandles tag retired
  let out := (transact hp point tag g s gone born).ret
  obtain ⟨A,sound,pub,ok⟩ := agree
  have preIds := perm_handles tag pre
  have postIds := perm_handles tag post
  have nd := postIds.nodup_iff.mp (frame_nodup sep' tag point ids'.inverse)
  have allow (r) (mr : r∈born) := view_allow fresh tag pool (fun p m => (ids' fresh List.mem_cons_self p m).2) r (issued r mr)
  have oldIds (i) (m : i∈gone) : i∈pool := by
    apply ids_in_pool ids _ (preIds.mem_iff.mpr _)
    rw [handles_append]; exact List.mem_append_right _ m
  have nd' : (reportHandles tag born).Nodup := by rw [handles_append] at nd;exact (List.nodup_append.mp nd).2.1
  have curr : old.lines∈family rows := mem_family.mpr ⟨⟨_,live⟩,_,List.mem_cons_self,rfl⟩
  have charge := forced_erase_bound arity hp point tag s sound pool stage.scope inj (family rows) (viewParts pos rows sep)
    (activity_published pos sep pub) old.lines curr p gone born oldIds allow (fun r m => same ▸ view_good fresh r (issued r m))
    nd' (fun r m => same ▸ view_arc fresh r (issued r m))
  have newStage := Stage.replace arity frame retired born (stage.congr (fun _ => pre.mem_iff)) inj
    (preIds.nodup_iff.mp (frame_nodup sep tag point ids.inverse)) nd oldIds allow (fun r m => ⟨_,view_good fresh r (issued r m)⟩)
  obtain ⟨B,valid,posted⟩ := (newStage.congr (fun _ => post.mem_iff.symm)).valid
  have shrunk := erase_covered live same sep
  have before (C) (m : C∈family next) (x) (inc : x∈C) (_ : x∉vertexFinset C) (res : s.db.links.actual.owner (tag x)≠none) :
      x∈(w.after (.erase old.lines p)).retained ∧ (w.after (.erase old.lines p)).span x⊆pledge s A (tag x) := by
    have inside : x∈covered next := by rw [←family_cover];exact mem_biUnion.mpr ⟨C,m,inc⟩
    have ⟨ne,prior⟩ := mem_erase.mp (shrunk ▸ inside)
    exact ⟨mem_erase.mpr ⟨ne,ok.resident x prior res⟩,by change w.span x⊆_;rw [ok.spans];rfl⟩
  have protect := placement hp arity pos A sound pool stage.scope inj gone born oldIds allow next sep' ids'.inverse
    (fun r m => List.mem_flatMap.mpr ⟨fresh,List.mem_cons_self,issued r m⟩) (w.after (.erase old.lines p))
    (erase_blocks old fresh p live same sep ok) before B posted
  let placed := snapshot next tag out B
  refine ⟨?_,placed.retained,placed.span,protect.1,B,valid,posted,protect.2⟩
  rw [ok.kept,ok.spans];exact charge

end DCH.Parametric.Outer.Catalog
