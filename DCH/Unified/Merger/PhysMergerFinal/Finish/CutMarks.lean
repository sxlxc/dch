module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPath
import Mathlib.Tactic

/-! Transport the mark scan to an arbitrary physical interval. Old
targets are either in the retirement list or retain readable links.
A point strictly between two fresh tips must not keep an old mark. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

theorem scan_sublist (gs : List SymCutGuard) (xs : List TaggedPoint) :
    (symGuardScan gs xs).2.Sublist xs := by
  induction gs generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons g gs ih =>
    let pre := MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) xs
    let mid := MarkerGap.readWhile (fun p => symLeX (.point p) g.hi) pre.rest
    have one : pre.taken ++ pre.rest = xs := Overlay.readWhile_append ..
    have two : mid.taken ++ mid.rest = pre.rest := Overlay.readWhile_append ..
    have sub := (ih mid.rest).trans (two ▸ List.sublist_append_right mid.taken mid.rest :
      mid.rest.Sublist pre.rest)
    exact (one ▸ ((List.Sublist.refl pre.taken).append sub) :
      (pre.taken ++ (symGuardScan gs mid.rest).2).Sublist xs)

theorem fresh_ends (w : Renew.Window) : (w.result.2.flatMap Cuts.ends).Sublist w.vertices :=
  (Cuts.order w.gaps _).trans (scan_sublist (symGuardScan w.guards w.markers).1 w.vertices)

theorem sub_lane (span : job.data.lane d = pre ++ vs ++ tail) :
    vs.Sublist (job.data.lane d) := by
  rw [span]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

theorem sorted (span : job.data.lane d = pre ++ vs ++ tail) (legal : J.Legal) :
    ∀ᶠ τ in levels, Back.Sorted τ vs := by
  filter_upwards [job.post.model.exact,TieBookWrapper.padded legal G] with τ model pad
  have ord := upperChain_increasing ((painted τ J G).side d).toFinset
  rw [←pad.legal.side_canonical d,←(model d).2.1,List.pairwise_map] at ord
  exact ord.sublist (sub_lane span)

def NoCollisions (vs : List Loc) (cs : List Cut) (fresh : List SymShortcut) (τ : Params) :=
  ∀ v ∈ vs, ∀ i ∈ v.shortcut, i ∉ cs.map Cut.addr → ∀ k ∈ fresh,
    (v.eval τ).1 ∉ Set.Ioo (k.left.eval τ).1 (k.right.eval τ).1

theorem safe_marks (span : job.data.lane d = pre ++ vs ++ tail)
    {τ : Params} (ord : Back.Sorted τ vs)
    (away : NoCollisions vs cs w.result.2 τ)
    (v : Loc) (mv : v ∈ vs) (mi : i ∈ v.shortcut) (keep : i ∉ cs.map Cut.addr) :
    ∀ zs ws, zs.map Cut.symbolic = w.result.2 → Mark.Trace false vs zs ws →
      v.addr ∉ Mark.keys ws := by
  intro zs ws eq trace hit
  obtain ⟨⟨q,c⟩,written,same⟩ := List.mem_map.mp hit
  obtain ⟨mq,mc⟩ := trace.mem written
  have eqv := List.inj_on_of_nodup_map (addr_cut span) mq mv same
  subst q
  have con : ∀ {l r : Loc}, l.point = r.point → Back.X τ l = Back.X τ r := by
    intro l r same; simp only [Back.X,Loc.eval,same]
  exact away _ mv _ mi keep c.symbolic (eq ▸ List.mem_map_of_mem mc)
    ((trace.correct con ord (Mark.inactive _ _ _) _ mv _ mc).mp written)

def Exposed (job : Work root I J K G u b flip p xs h f src out) (d : Bool) (vs : List Loc) :=
  ∀ v ∈ vs, ¬ Sheltered (job.data.lane d) v

theorem locate_mark (vis : Visible job d g) (m : v ∈ job.data.lane d) {r : Row}
    (rd : (trimmed g vs).lookup v.addr = some r) :
    LaneMark (job.data.lane d) v (r 7) := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem m
  obtain ⟨_,lk,_,_,key⟩ := loc_fields job eq
  obtain ⟨_,read,fields⟩ := read_update ((vis _ m).1.trans lk) (laneTail vs) 1 .nil
  cases Option.some.inj (rd.symm.trans read)
  simpa +decide [fields] using key

theorem mark_ready (a : Shadow root d (surviving job d) job.ext)
    (inc : cs ⊆ surviving job d) (sub : HeapSub job.ext g) (clear : Exposed job d vs)
    (span : job.data.lane d = pre ++ vs ++ tail) (legal : J.Legal)
    (apart : ∀ᶠ τ in levels, NoCollisions vs cs w.result.2 τ) :
    Slab.MarksReady (trimmed (retained g cs) vs) (cs.map Cut.addr) vs w.result.2 := by
  obtain ⟨τ,ord,safe⟩ := ((sorted span legal).and apart).exists
  intro v mv r rd
  have live := (sub_lane span).subset mv
  have tag := (locate_mark (visible a inc sub) live rd).resolve_right (fun h => clear _ mv h.2)
  cases e : v.shortcut with
  | none => exact .inl (by rw [tag,e]; rfl)
  | some i =>
    have mi : i ∈ v.shortcut := e
    refine .inr ⟨i,by rw [tag,e];rfl,?_⟩
    by_cases old : i ∈ cs.map Cut.addr
    · exact .inl old
    obtain ⟨c,mc,eq⟩ := job.post.targets d v live i mi
    have member := member_surviving job mc
    rw [eq] at member
    obtain ⟨off,_,lk,flag⟩ := live_owner a inc member old
    have hit : (retained g cs).lookup i = some _ :=
      (Arena.clearedRows_lookup ..).trans ((ite_eq_right off).trans (sub _ _ lk))
    obtain ⟨_,ptr,fields⟩ := read_update hit (laneTail vs) 1 .nil
    exact .inr ⟨⟨_,ptr,by simp +decide [fields,flag]⟩,safe_marks span ord safe v mv mi old⟩

theorem lane_data (a : Shadow root d (surviving job d) job.ext)
    (inc : cs ⊆ surviving job d) (sub : HeapSub job.ext g) (clear : Exposed job d vs)
    (span : job.data.lane d = pre ++ vs ++ tail) (legal : J.Legal)
    (pts : w.vertices = vs.map Loc.point) (pool : ∃ U, w.InPool U)
    (apart : ∀ᶠ τ in levels, NoCollisions vs cs w.result.2 τ) :
    LaneData (retained g cs) vs cs w (successor vs tail) := by
  have vis := visible a inc sub
  obtain ⟨_,ord⟩ := (sorted span legal).exists
  exact ⟨next_saved vis span,path vis span,pts,Back.nodup ord,cache_cut span,
    by rw [←pts];exact fresh_ends w,pool,mark_ready a inc sub clear span legal apart⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
