module
public import DCH.Unified.Merger.SpineFront.CutFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f s owned ext x a lo hi rows l r)

variable {y : Data} {vs us : List Loc} {d : Bool} {c z : Cut} {v w : Loc}
  (out : Forecast x y I J K G b false a lo hi xs vs)
variable {dst patch : Heap} {idx : IncidentRec} {m : Full} {e : Option Endpoints}
  (step : DroppedCut root x b (obsolete x b a lo hi false xs) ext dst)
  (cells : PivotCells a idx dst) (dis : patch.Disjoint dst)
  (ready : PacketReady x a lo hi xs patch vs m)
  (ends : Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e)

abbrev spliced (k : Heap) (a : Anchors) (idx : IncidentRec) (g : Heap) (lo hi : Loc)
    (e : Option Endpoints) := linked (k ∪ stripped a idx g) (pins lo) (pins hi) e

include post step cells in
theorem PostSlab.idx_addr {base g : Heap} {tab : IncidentTable}
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h) :
    idx.addr = (tab a.pivot).addr := by
  obtain ⟨_,rd,_,_,tag⟩ := cells.loc
  obtain ⟨_,lk,_,_,ptr⟩ := (post.pivot_cells live ov step).loc
  exact Word.ptr.inj (tag.symm.trans ((congrFun (Option.some.inj (rd.symm.trans lk)) 6).trans ptr))

include post step cells dis ready ends
theorem PostSlab.keep_pin {i} (key : i ∈ cutKeys x) (mem : i ∈ dst) :
    (spliced patch a idx dst lo hi e).lookup i = dst.lookup i := by
  obtain ⟨base,_,tab,live,ov⟩ := post.input
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have sep := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.2
  have away {j} (m : j ∈ laneIds x) : i ≠ j := fun e => sep _ m _ key e.symm
  have old : i ∈ base := by
    rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_left _ (List.mem_append_right _ key))
  have ni : i ≠ idx.addr := by
    rw [post.idx_addr step cells live ov]
    exact fun e => live.placed.fresh _ (List.mem_toFinset.mpr mp) (e ▸ old)
  have avoid {z : Loc} (mz : z ∈ [lo,a.pivot,hi]) : Avoids i (pins z) :=
    ⟨away (loc_key (inAll (anchor_lane post.near mz))),
     away (node_key (inAll (anchor_lane post.near mz)))⟩
  have free : i ∉ patch := fun hit => dis _ hit mem
  have off (z) (mz : z ∈ vs) : Avoids i (pins z) :=
    avoid_live free ⟨ready.assets.loc mz,ready.tagged.mem mz⟩
  rw [spliced,(caps ends).away (avoid (z:=lo) (by simp)) (avoid (z:=hi) (by simp)) off,
    Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne (away (loc_key mp)),
    Finmap.lookup_erase_ne (away (cache_key mp)),Finmap.lookup_erase_ne (away (node_key mp)),
    Finmap.lookup_erase_ne ni]

theorem PostSlab.retain_pin {west east : Loc} (old : z ∈ x.cuts d)
    (same : c.addr = z.addr) (left : c.left = z.left) (right : c.right = z.right)
    (mem : z ∈ retainedCuts x b (obsolete x b a lo hi false xs) d)
    (pin : PinnedRow (retarget ext lo a.pivot hi west.cache east.cache) c v w) :
    PinnedRow (retarget (spliced patch a idx dst lo hi e) lo a.pivot hi west.cache east.cache) c v w := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have keep {i} (n : i ∈ z.ids) (m : i ∈ dst) :=
    post.keep_pin step cells dis ready ends (List.mem_flatMap.mpr ⟨_,Cut.both old,n⟩) m
  obtain ⟨v₀,w₀,_,_,lk,wl,wr⟩ := post.exterior.cuts d z old
  obtain ⟨defs,q,rd,l,r⟩ := post.definitions old
  have eq := Option.some.inj (lk.symm.trans rd)
  have before : PinnedRow ext z v₀ w₀ := ⟨defs,q,rd,l,r,eq ▸ wl,eq ▸ wr⟩
  have off (i) (n : i ∈ [z.left.cache,z.right.cache]) {q : Loc} (mq : q ∈ [lo,a.pivot,hi]) :
      guardTarget a.pivot q ≠ some i := by
    intro hit
    obtain ⟨_,lk',_,ptr⟩ := post.cut_access (anchor_lane post.near mq) (guardTarget_eq_some.mp hit).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl
    · exact Cut.no_ptr ((congrFun (Option.some.inj (defs.1.symm.trans lk')) 0).trans ptr)
    exact Cut.no_ptr ((congrFun (Option.some.inj (defs.2.symm.trans lk')) 0).trans ptr)
  have marked : PinnedRow (retarget dst lo a.pivot hi west.cache east.cache) c v w := by
    unfold PinnedRow Definitions at pin ⊢
    rw [same,left,right] at pin ⊢
    exact step.retarget_pins live.graph mem _ _ _ _ _
      (fun i n => ⟨off i n (by simp),off i n (by simp)⟩) before pin
  have lift {i} {q : Row} (n : i ∈ z.ids)
      (lk : (retarget dst lo a.pivot hi west.cache east.cache).lookup i = some q) :
      (retarget (spliced patch a idx dst lo hi e) lo a.pivot hi west.cache east.cache).lookup i =
        some q := by
    have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [retarget_keys,Finmap.mem_keys] at m
    have transfer {g k : Heap} (eq : g.lookup i = k.lookup i) (p : Option ℕ) (j : Fin 10) (val : Word) :
        (updField g p j val).lookup i = (updField k p j val).lookup i := by
      by_cases e : p = some i
      · subst p;simp only [updField,eq];cases k.lookup i <;> simp [eq]
      rw [updField_lookup_ne _ _ e,updField_lookup_ne _ _ e,eq]
    have eq := keep n m
    refine Eq.trans ?_ lk
    exact transfer (transfer eq _ _ _) _ _ _
  obtain ⟨⟨a1,a2⟩,_,rd,rest⟩ := marked
  exact ⟨⟨lift (by rw [left];simp [Cut.ids]) a1,lift (by rw [right];simp [Cut.ids]) a2⟩,
    _,lift (by rw [same];simp [Cut.ids]) rd,rest⟩

end DCH.Unified.Merger.SpineFront
