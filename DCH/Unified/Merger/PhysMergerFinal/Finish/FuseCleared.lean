module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWipe
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentSite
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



def wiped (vs : List Loc) : Relabel.Links :=
  ⟨Loc.incident,fun v => (wipe vs v).shortcut⟩

def cleared (x : Data) (d : Bool) (cs : List Cut) (vs : List Loc) :=
  { Incident.data (wiped vs) (discard x d cs) with
    presentation := some (fun b => (x.serial b).map (Incident.site (wiped vs))) }

theorem cleared_cuts (b : Bool) :
    (cleared x d cs vs).cuts b = ((discard x d cs).cuts b).map (Relabel.cut (wiped vs)) := rfl

theorem cleared_serial (b : Bool) :
    (cleared x d cs vs).serial b = (x.serial b).map (Incident.site (wiped vs)) := by
  rw [Data.serial]
  exact ite_eq_left ((x.serial_perm b).map (Incident.site _))

theorem cleared_family (b : Bool) :
    (cleared x d cs vs).family τ b = (discard x d cs).family τ b := by
  rw [Data.family,cleared_cuts,List.filterMap_map]
  rfl

def cleaned (h : Heap) : List Loc → Heap
  | [] => h
  | v :: vs => cleaned (updField h (some v.addr) 7 .nil) vs

@[simp] theorem cleaned_keys : (cleaned h vs).keys = h.keys := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => rw [cleaned,ih,updField_keys]

theorem cleaned_append : cleaned h (xs ++ ys) = cleaned (cleaned h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append,cleaned,cleaned,ih]

theorem cleaned_keep (off : i ∉ vs.map Loc.addr) : (cleaned h vs).lookup i = h.lookup i := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [cleaned,ih off.2]
    exact updField_lookup_ne _ _ (fun e => off.1 (Option.some.inj e).symm)

theorem cleaned_read (rd : h.lookup i = some row) :
    ∃ w, (cleaned h vs).lookup i = some w ∧ (∀ j, j ≠ 7 → w j = row j) ∧
      w 7 = (if i ∈ vs.map Loc.addr then .nil else row 7) := by
  induction vs generalizing h row with
  | nil => exact ⟨_,rd,fun _ _ => rfl,by simp⟩
  | cons v vs ih =>
    rw [cleaned,List.map_cons]
    by_cases eq : i = v.addr
    · subst i
      obtain ⟨r,lk,old,last⟩ := ih (updField_lookup_self 7 .nil rd)
      exact ⟨_,lk,fun j ne => (old _ ne).trans (Function.update_of_ne ne ..),by simp [last]⟩
    obtain ⟨r,lk,old,last⟩ := ih ((updField_lookup_ne (optA:=some v.addr) 7 .nil
      (fun e => eq (Option.some.inj e).symm)).trans rd)
    exact ⟨_,lk,old,by simp [eq,last]⟩


theorem cleaned_lookup : (cleaned h vs).lookup i = (h.lookup i).map
    (fun r => if i ∈ vs.map Loc.addr then Function.update r 7 .nil else r) := by
  by_cases outside : i ∉ vs.map Loc.addr
  · rw [cleaned_keep outside]
    simp [outside]
  cases rd : h.lookup i with
  | none =>
    have no : i ∉ h := fun m => by
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
      rw [rd] at lk
      contradiction
    rw [Finmap.lookup_eq_none.mpr (by rwa [←Finmap.mem_keys,cleaned_keys,Finmap.mem_keys])]
    rfl
  | some r =>
    obtain ⟨w,lk,keep,set⟩ := cleaned_read (vs:=vs) rd
    rw [lk,Option.map_some,ite_eq_left (not_not.mp outside)]
    congr 1
    funext j
    by_cases e : j = 7
    · simp [e,set,not_not.mp outside]
    exact (keep j e).trans (Function.update_of_ne e ..).symm

@[simp] theorem cleared_addresses :
    (xs.map (wipe vs)).map Loc.addr = xs.map Loc.addr := by
  rw [List.map_map];rfl

@[simp] theorem cleared_points :
    (xs.map (wipe vs)).map Loc.point = xs.map Loc.point := by
  rw [List.map_map];rfl

theorem cleared_ids :
    (cleared x d cs vs).ids root = (discard x d cs).ids root := by
  have same := Incident.body (wiped vs) (discard x d cs)
  simp only [Data.bodyIds,Data.ids,List.tail_cons] at same
  exact congrArg (root :: ·) same

theorem Removed.wiped_lanes (del : Removed root d h (x.cuts d) gone cs k)
    (a : State x root h) (b) :
    SpineFront.FullLanes (cleaned k vs) b ((x.lane b).map (wipe vs)) := by
  refine ⟨by rw [cleared_addresses];exact (a.lanes _).unique,?_⟩
  intro i hi
  let xs := x.lane b
  have m : i < xs.length := by simpa using hi
  obtain ⟨side,virt,⟨_,rd,base,succ,cache,before_,tag,node,cut⟩,_,lk,same,back⟩ :=
    (a.lanes b).cells i m
  have off := off_addr (b:=d) a (List.getElem_mem (l:=x.lane b) m)
  obtain ⟨_,adr,old,mark⟩ := cleaned_read (vs:=vs) ((del.outside off.1).trans rd)
  obtain ⟨_,p,bytes,_⟩ := cleaned_read (vs:=vs) ((del.outside off.2.1).trans lk)
  dsimp only
  rw [List.getElem_map,cleared_addresses]
  refine ⟨side,virt,⟨_,adr,?_,?_,?_,?_,?_,?_,?_⟩,_,p,?_,?_⟩
  · exact (old 0 (by decide)).trans base
  · exact (old 1 (by decide)).trans succ
  · exact (old 2 (by decide)).trans cache
  · exact (old 3 (by decide)).trans before_
  · exact (old 4 (by decide)).trans tag
  · exact (old 5 (by decide)).trans node
  · rw [mark]
    simp only [wipe,cut]
    split <;> rfl
  · intro j lt
    exact (bytes j (by omega)).trans (same j lt)
  exact (bytes 6 (by decide)).trans back

theorem wipe_bracket (br : Bracket xs u a z)
    (clear : ∀ v ∈ xs, v.addr ∈ vs.map Loc.addr → v.shortcut ≠ some u.addr) :
    Bracket (xs.map (wipe vs)) (Relabel.cut (wiped vs) u) (wipe vs a) (wipe vs z) := by
  have same (v) (m : v ∈ xs) : (wipe vs v).shortcut = some u.addr ↔
      v.shortcut = some u.addr := by
    change (if v.addr ∈ vs.map Loc.addr then none else v.shortcut) = some u.addr ↔ _
    split
    next yes => exact iff_of_false (by simp) (clear _ m yes)
    rfl
  refine ⟨List.mem_map_of_mem br.left,List.mem_map_of_mem br.right,
    mt (same _ br.left).mp br.neLeft,mt (same _ br.right).mp br.neRight,
    ?_,?_,?_,?_⟩
  · rw [cleared_points];exact br.leftTip
  · rw [cleared_points];exact br.rightTip
  · obtain ⟨v,m,p⟩ := br.nonempty
    exact ⟨_,List.mem_map_of_mem m,(same _ m).mpr p⟩
  filter_upwards [br.run] with τ run
  refine ⟨List.pairwise_map.mpr run.1,?_⟩
  intro v mv
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp mv
  exact (same _ m).trans (run.2 _ m)


structure Deletion (x : Data) (h : Heap) (root : ℕ) (d : Bool)
    (vs : List Loc) (gone cs : List Cut) (k : Heap) : Prop where
  removed : Removed root d h (x.cuts d) gone cs k
  seen : ∀ u ∈ gone, ∀ v ∈ x.lane d, v.shortcut = some u.addr → v ∈ vs
  covered : ∀ v ∈ vs, ∀ i, v.shortcut = some i → i ∈ gone.map Cut.addr
  deck : Stable h k root d cs

theorem Deletion.inventory (m : Deletion x h root d vs gone cs k)
    (a : State x root h) :
    ((discard x d cs).ids root).Nodup ∧
      (∀ i ∈ (discard x d cs).ids root, i ∈ k) ∧
      ((discard x d cs).ids root).Disjoint (gone.flatMap Cut.ids) := by
  have perm := m.removed.ids
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr a.unique)
  have off : ((discard x d cs).ids root).Disjoint (gone.flatMap Cut.ids) :=
    fun {_} old del => nd.2.2 _ old _ del rfl
  exact ⟨nd.1,fun i n => m.removed.domain.mpr
    ⟨a.live i (perm.subset (List.mem_append_left _ n)),off n⟩,off⟩

theorem Deletion.survivor (m : Deletion x h root d vs gone cs k)
    (a : State x root h) (mu : u ∈ (discard x d cs).cuts b) (mv : v ∈ vs) :
    v.shortcut ≠ some u.addr := by
  intro mark
  have hit := (Cut.addr_sub _).subset (m.covered v mv _ mark)
  have old : u.addr ∈ (discard x d cs).ids root :=
    cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mu,List.mem_cons_self⟩)
  exact (m.inventory a).2.2 old hit

theorem Deletion.previous (m : Deletion x h root d vs gone cs k)
    (mu : u ∈ (discard x d cs).cuts b) : u ∈ x.cuts b := by
  change u ∈ (if d = b then cs else x.cuts b) at mu
  split at mu
  next eq => subst b;exact m.removed.order.subset (List.mem_append_right _ mu)
  exact mu


theorem Deletion.heads (m : Deletion x h root d vs gone cs k)
    (a : State x root h) (b : Bool) :
    ∃ row, k.lookup root = some row ∧ row (cutHeadField b) = optPtr (Chord.first (discard x d cs) b) := by
  by_cases eq : d = b
  · subst b
    rw [Chord.first,own]
    exact m.deck.header
  rw [Chord.first,other eq]
  obtain ⟨_,lk,f⟩ := a.heads b
  obtain ⟨_,rd,z⟩ := m.removed.other_head (pool_clear a) lk eq
  exact ⟨_,rd,z.trans f⟩

theorem Deletion.guards (m : Deletion x h root d vs gone cs k)
    (a : State x root h) : SpineFront.GuardRows (discard x d cs) k := by
  intro b u mu
  obtain ⟨l,r,br,p⟩ := a.guards b u (m.previous mu)
  refine ⟨l,r,br,?_⟩
  by_cases ne : d = b
  · subst b
    rw [own] at mu
    exact m.deck.pins _ mu _ _ p
  have keep (i) (hit : i ∈ u.ids) := m.removed.outside (pool_disjoint a ne (m.previous mu) hit)
  obtain ⟨⟨lp,rp⟩,_,lk,fields⟩ := p
  exact ⟨⟨(keep u.left.cache (by simp [Cut.ids])).trans lp,(keep u.right.cache (by simp [Cut.ids])).trans rp⟩,
    _,(keep _ List.mem_cons_self).trans lk,fields⟩

theorem Deletion.mark (m : Deletion x h root d vs gone cs k)
    (a : State x root h) (mu : v ∈ x.lane b) (off : v ∉ vs) (eq : v.shortcut = some i) :
    i ∈ ((discard x d cs).cuts b).map Cut.addr := by
  have old := a.marks b v mu i eq
  by_cases ne : d = b
  · subst b
    rw [own]
    have hit := (m.removed.order.map Cut.addr).symm.subset old
    rw [List.map_append] at hit
    rcases List.mem_append.mp hit with yes|yes
    · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp yes
      exact (off (m.seen _ mem v mu eq)).elim
    exact yes
  rwa [other ne]


theorem Frame.deletion (fr : Frame x h root d vs gone cs g)
    (del : Removed root d h (x.cuts d) gone cs k) (eq : agrees root (x.cuts d) g k) :
    Deletion x h root d vs gone cs k :=
  ⟨del,fr.seen,fr.covered,
    fr.deck.transfer (fun i mem => (eq i (sub_deck fr.sub mem)).symm)⟩

theorem clear_pool (a : State x root h) (inc : vs ⊆ x.lane d)
    (mi : i ∈ root :: (x.cuts b).flatMap Cut.ids) : (cleaned k vs).lookup i = k.lookup i := by
  apply cleaned_keep
  intro m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact (off_addr (b:=b) a (inc mv)).1 mi

theorem Frame.cleared (fr : Frame x h root d vs gone cs g)
    (lane : x.lane d = pre ++ vs ++ tail)
    (del : Removed root d h (x.cuts d) gone cs k) (eq : agrees root (x.cuts d) g k) :
    State (cleared x d cs vs) root (cleaned k vs) := by
  have a := fr.state
  have m := fr.deletion del eq
  have inc : vs ⊆ x.lane d := fun _ n => by simp [lane,n]
  obtain ⟨nd,live,_⟩ := m.inventory a
  refine ⟨by rw [cleared_ids];exact nd,?_,?_,del.wiped_lanes a,?_,?_,?_⟩
  · intro i mi
    rw [cleared_ids] at mi
    rw [←Finmap.mem_keys,cleaned_keys,Finmap.mem_keys]
    exact live _ mi
  · intro b
    obtain ⟨_,rd,z⟩ := m.heads a b
    refine ⟨_,(clear_pool (b:=b) a inc List.mem_cons_self).trans rd,?_⟩
    rw [Chord.first,cleared_cuts,List.map_map]
    exact z

  · intro b
    filter_upwards [a.order b] with τ ord
    exact List.pairwise_map.mpr ord
  · intro b q m_q
    rw [cleared_cuts] at m_q
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m_q
    obtain ⟨l,r,br,⟨lp,rp⟩,row,lk,pin⟩ := m.guards a _ u mu
    have keep (i) (mi : i ∈ u.ids) :=
      clear_pool (k:=k) a inc (.tail _ (List.mem_flatMap.mpr ⟨_,m.previous mu,mi⟩))
    refine ⟨_,_,wipe_bracket br (vs:=vs) (fun _ mv hit =>
      m.survivor a mu (a.mem_marked (b:=b) mv inc hit).1),?_,row,?_,?_⟩
    · exact ⟨(keep u.left.cache (by simp [Cut.ids])).trans lp,(keep u.right.cache (by simp [Cut.ids])).trans rp⟩
    · exact (keep _ List.mem_cons_self).trans lk
    exact pin
  intro b v mv i hit
  change v ∈ (x.lane b).map (wipe vs) at mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  change (if w.addr ∈ vs.map Loc.addr then none else w.shortcut) = some i at hit
  split at hit
  · contradiction
  next no =>
    rw [cleared_cuts,List.map_map]
    exact m.mark a mw (fun m => no (List.mem_map_of_mem m)) hit

theorem Frame.cleared_links (fr : Frame x h root d vs gone cs g)
    (lane : x.lane d = pre ++ vs ++ tail)
    (del : Removed root d h (x.cuts d) gone cs k) (eq : agrees root (x.cuts d) g k)
    (old : ∀ b, Links h root b (x.cuts b)) (b) :
    Links (cleaned k vs) root b ((Fuse.cleared x d cs vs).cuts b) := by
  have a := fr.state
  have m := fr.deletion del eq
  have inc : vs ⊆ x.lane d := fun _ n => by simp [lane,n]

  have state_ := fr.cleared lane del eq
  refine ⟨distinct_list state_ b,state_.heads b,?_,?_⟩
  all_goals
    rw [cleared_cuts,List.map_map]
    by_cases e : d = b
    · subst b
      rw [own]
      first | refine m.deck.forward.move ?_ | refine m.deck.backward.move ?_
      intro i mi q rd
      try rw [List.mem_reverse] at mi
      exact ⟨_,(clear_pool (b:=d) a inc (.tail _
        ((Cut.addr_sub _).subset ((List.map_subset _ fr.sub) mi)))).trans rd,rfl⟩
    rw [other e]
    first | refine (old b).forward.move ?_ | refine (old b).backward.move ?_
    intro i mi q rd
    try rw [List.mem_reverse] at mi
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mi
    have fixed := (del.outside (pool_disjoint a e mu List.mem_cons_self)).trans rd
    refine ⟨_,(clear_pool (b:=b) a inc (.tail _
      (List.mem_flatMap.mpr ⟨_,mu,List.mem_cons_self⟩))).trans fixed,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
