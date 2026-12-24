module
public import DCH.Unified.Merger.DisjointCoreBack.CutMark

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Slab
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate InitLane SymbolicCreate MergerBands
open TieBookWrapper (Heap Row Split)
open scoped Classical

variable {h f : Heap} {old : List ℕ} {vs : List Loc}

theorem path_live (a : Cuts.path h vs) : ∀ v ∈ vs, v.addr ∈ h := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact Finmap.mem_of_lookup_eq_some a.1.choose_spec.1
    exact ih a.2.2 z m

private theorem path_spine (a : Cuts.path h vs) : Spine 1 h (first vs) (vs.map Loc.addr) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨⟨r,rd,next,_⟩,_,tail⟩ := a
    exact ⟨rfl,r,rd,next.symm ▸ ih tail⟩

private theorem spine_unique {j : Fin 10} {w : Word} {xs ys : List ℕ}
    (a : Spine j h w xs) (b : Spine j h w ys) : xs = ys := by
  induction xs generalizing w ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (Word.noConfusion (a.symm.trans b.1))
  | cons x xs ih =>
    cases ys with
    | nil => exact (Word.noConfusion (b.symm.trans a.1))
    | cons y ys =>
      obtain ⟨cur,r,rd,tail⟩ := a
      obtain ⟨cur',q,rd',tail'⟩ := b
      obtain rfl := Word.ptr.inj (cur.symm.trans cur')
      obtain rfl := Option.some.inj (rd.symm.trans rd')
      rw [ih tail tail']

private theorem spine_suffix {j : Fin 10} {w : Word} {xs ys : List ℕ}
    (a : Spine j h w (xs ++ ys)) : ∃ u, Spine j h u ys := by
  induction xs generalizing w with
  | nil => exact ⟨w,a⟩
  | cons x xs ih => exact ih a.2.choose_spec.2

theorem path_nodup (a : Cuts.path h vs) : (vs.map Loc.addr).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    refine List.nodup_cons.mpr ⟨?_,ih a.2.2⟩
    intro m
    obtain ⟨pre,post,eq⟩ := List.append_of_mem m
    have full := path_spine a
    obtain ⟨u,b⟩ := spine_suffix (eq ▸ path_spine a.2.2)
    have same := spine_unique full (b.1 ▸ b)
    have len := congrArg List.length eq
    have len' := congrArg List.length same
    simp at len len'
    omega

theorem path_prefix (a : Cuts.path f vs) (read : ∀ v ∈ vs, ∀ r,
    f.lookup v.addr = some r → ∃ q, h.lookup v.addr = some q ∧
      ((vs.map Loc.addr).getLast? ≠ some v.addr → q 1 = r 1))
    (nd : (vs.map Loc.addr).Nodup) : LanePrefix h vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,rd,next,_⟩,_,tail⟩ := a
    obtain ⟨q,hq,link⟩ := read v List.mem_cons_self r rd
    have last (ne : vs ≠ []) : ((v::vs).map Loc.addr).getLast? = (vs.map Loc.addr).getLast? := by
      cases vs <;> simp_all [List.getLast?_eq_some_getLast]
    refine ⟨⟨q,hq,fun ne => (link (fun e => (List.nodup_cons.mp nd).1
      (List.mem_of_getLast? ((last ne).symm.trans e)))).trans next⟩,ih tail ?_ (List.nodup_cons.mp nd).2⟩
    intro w mw r rd
    obtain ⟨q,hq,link⟩ := read w (.tail _ mw) r rd
    exact ⟨q,hq,fun ne => link ((last (List.ne_nil_of_mem mw)) ▸ ne)⟩

theorem tag_track {cs : List Cut} {p : Word} (a : Cuts.linked h cs p)
    (sub : HeapSub h f) : Mark.track f cs := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih => exact ⟨⟨_,sub _ _ a.1,rfl,rfl,rfl⟩,ih a.2⟩

theorem linked_tagged {cs : List Cut} {p : Word} (a : Cuts.linked h cs p)
    (members : cs.map Cut.addr ⊆ old) :
    Cuts.linkedRows (fun c l r => Function.update (cutRow c l r) 3 (.scalar 1))
      (tagRetired h old) cs p := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_,ih a.2 (fun i m => members (.tail _ m))⟩
    rw [tagRetired_lookup,a.1]
    simp [members List.mem_cons_self]

theorem retired_defs {cs : List Cut} (inv : Inventory h (cs.flatMap Cut.ids))
    (a : Cuts.Definitions h cs) : Cuts.Definitions (tagRetired h (cs.map Cut.addr)) cs := by
  have keys : ((cs.map Cut.addr) ++ (cs.flatMap fun c => [c.left.cache,c.right.cache])).Perm
      (cs.flatMap Cut.ids) := by
    clear inv a
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      simp only [List.map_cons,List.flatMap_cons,List.cons_append,Cut.ids]
      apply List.Perm.cons
      let tails := cs.flatMap fun c => [c.left.cache,c.right.cache]
      change (cs.map Cut.addr ++ ([c.left.cache,c.right.cache] ++ tails)).Perm
        ([c.left.cache,c.right.cache] ++ cs.flatMap Cut.ids)
      exact (List.perm_append_comm_assoc _ _ _).trans (ih.append_left _)
  have sep := (List.nodup_append.mp (keys.nodup_iff.mpr inv.simple)).2.2
  intro c mc
  have keep (i : ℕ) (m : i ∈ [c.left.cache,c.right.cache]) :
      (tagRetired h (cs.map Cut.addr)).lookup i = h.lookup i := by
    have off : i ∉ cs.map Cut.addr := fun e => sep i e i (List.mem_flatMap.mpr ⟨c,mc,m⟩) rfl
    rw [tagRetired_lookup]
    simp [off]
  exact ⟨(keep _ (by simp)).trans (a c mc).1,(keep _ (by simp)).trans (a c mc).2⟩

/-- Field-seven edits preserve all the payloads read by renewal. -/
def ReadFields (h f : Heap) : Prop :=
  ∀ i r, h.lookup i = some r → ∃ q, f.lookup i = some q ∧ ∀ j : Fin 10, j ≠ 7 → q j = r j

theorem read_clear : ReadFields h (clearRetired h old vs) :=
  fun _ _ => clear_keep old vs

private theorem point_move (keep : ReadFields h f) {i p}
    (a : TaggedPointRow h i p) : TaggedPointRow f i p := by
  obtain ⟨r,rd,x,y,z⟩ := a
  obtain ⟨q,lk,e⟩ := keep _ _ rd
  exact ⟨q,lk,(e 0 (by decide)).trans x,(e 1 (by decide)).trans y,(e 2 (by decide)).trans z⟩

private theorem x_move (keep : ReadFields h f) {i p} (a : SymXRow h i p) : SymXRow f i p := by
  cases p with
  | point p =>
    obtain ⟨r,a,rd,z,pt,hp⟩ := a
    obtain ⟨q,lk,e⟩ := keep _ _ rd
    exact ⟨q,a,lk,(e 0 (by decide)).trans z,(e 1 (by decide)).trans pt,point_move keep hp⟩
  | meet p q r s =>
    obtain ⟨row,a,b,c,d,rd,f0,f1,f2,f3,f4,hp,hq,hr,hs⟩ := a
    obtain ⟨w,lk,e⟩ := keep _ _ rd
    exact ⟨w,a,b,c,d,lk,(e 0 (by decide)).trans f0,(e 1 (by decide)).trans f1,
      (e 2 (by decide)).trans f2,(e 3 (by decide)).trans f3,(e 4 (by decide)).trans f4,
      point_move keep hp,point_move keep hq,point_move keep hr,point_move keep hs⟩

private theorem shortcut_move (keep : ReadFields h f) {i p}
    (a : SymShortcutRow h i p) : SymShortcutRow f i p := by
  obtain ⟨r,l,z,rd,h0,h1,hl,hz⟩ := a
  obtain ⟨q,lk,e⟩ := keep _ _ rd
  exact ⟨q,l,z,lk,(e 0 (by decide)).trans h0,(e 1 (by decide)).trans h1,
    point_move keep hl,point_move keep hz⟩

theorem path_move (keep : ReadFields h f) (a : Cuts.path h vs) : Cuts.path f vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,rd,n,c⟩,pt,tail⟩ := a
    obtain ⟨q,lk,e⟩ := keep _ _ rd
    exact ⟨⟨q,lk,(e 1 (by decide)).trans n,(e 2 (by decide)).trans c⟩,point_move keep pt,ih tail⟩

private theorem point_cells (keep : ReadFields h f) {g g' : Heap} (rows : ReadFields g g')
    {ps ids} (a : PtCells h g ps ids) : PtCells f g' ps ids := by
  induction ps generalizing ids with
  | nil => cases ids <;> exact a
  | cons p ps ih =>
    cases ids with
    | nil => exact a
    | cons i ids =>
      obtain ⟨⟨r,j,rd,x,y,z,pt⟩,tail⟩ := a
      obtain ⟨q,lk,e⟩ := rows _ _ rd
      exact ⟨⟨q,j,lk,(e 0 (by decide)).trans x,(e 1 (by decide)).trans y,
        (e 2 (by decide)).trans z,point_move keep pt⟩,ih tail⟩

private theorem guard_cells (keep : ReadFields h f) {g g' : Heap} (rows : ReadFields g g')
    {gs ids} (a : GuardCells h g gs ids) : GuardCells f g' gs ids := by
  induction gs generalizing ids with
  | nil => cases ids <;> exact a
  | cons p ps ih =>
    cases ids with
    | nil => exact a
    | cons i ids =>
      obtain ⟨⟨r,j,l,z,rd,x,y,t,next,c,lo,hi⟩,tail⟩ := a
      obtain ⟨q,lk,e⟩ := rows _ _ rd
      exact ⟨⟨q,j,l,z,lk,(e 0 (by decide)).trans x,(e 1 (by decide)).trans y,
        (e 2 (by decide)).trans t,(e 3 (by decide)).trans next,
        shortcut_move keep c,x_move keep lo,x_move keep hi⟩,ih tail⟩

private theorem gap_cells (keep : ReadFields h f) {g g' : Heap} (rows : ReadFields g g')
    {gs ids} (a : GapCells h g gs ids) : GapCells f g' gs ids := by
  induction gs generalizing ids with
  | nil => cases ids <;> exact a
  | cons p ps ih =>
    cases ids with
    | nil => exact a
    | cons i ids =>
      obtain ⟨⟨r,l,z,rd,x,y,next,lo,hi⟩,tail⟩ := a
      obtain ⟨q,lk,e⟩ := rows _ _ rd
      exact ⟨⟨q,l,z,lk,(e 0 (by decide)).trans x,(e 1 (by decide)).trans y,
        (e 2 (by decide)).trans next,x_move keep lo,x_move keep hi⟩,ih tail⟩

theorem ready_clear {s : Renew.Machine} {w : Renew.Window}
    (a : Renew.Ready s w f) (live : ∀ v ∈ vs, v.addr ∈ f) :
    Renew.Ready ⟨s.reg,clearRetired s.heap old vs⟩ w (clearRetired f old vs) := by
  obtain ⟨scratch,eq,sep,size,blocks⟩ := a.scratch
  have sep' : scratch.Disjoint (clearRetired f old vs) := fun i m n =>
    sep i m (by rwa [← Finmap.mem_keys,clear_keys,Finmap.mem_keys] at n)
  have heap : clearRetired s.heap old vs = scratch ∪ clearRetired f old vs :=
    eq ▸ clear_union sep live
  refine ⟨⟨scratch,heap,sep',size,blocks⟩,?_,?_,?_,?_⟩
  · obtain ⟨ids,head,rows⟩ := a.guards
    exact ⟨ids,head,guard_cells read_clear read_clear rows⟩
  · obtain ⟨ids,head,rows⟩ := a.markers
    exact ⟨ids,head,point_cells read_clear read_clear rows⟩
  · obtain ⟨ids,head,rows⟩ := a.vertices
    exact ⟨ids,head,point_cells read_clear read_clear rows⟩
  obtain ⟨ids,head,rows⟩ := a.gaps
  exact ⟨ids,head,gap_cells read_clear read_clear rows⟩

end DCH.Unified.Merger.DisjointCoreBack.Slab
