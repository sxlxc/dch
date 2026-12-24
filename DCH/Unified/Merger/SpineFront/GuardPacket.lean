module
public import DCH.Unified.Merger.SpineFront.GuardTransfer
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Extract CutList

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

/-- The two extra conditions on the edited lane concern historical cuts.
When the old defining endpoints are present, both follow from the edit.
For a pure deletion both follow without a condition on the old endpoints. -/
structure RetainedGuards (x y : Data) (b : Bool) (pivot : Loc) (vs : List Loc) : Prop where
  tips : ∀ c ∈ y.cuts b, ∀ q ∈ [c.left.point,c.right.point],
    q ∈ (y.lane b).map Loc.point → q ∈ (x.lane b).map Loc.point
  clipped : ∀ c ∈ y.cuts b, pivot.shortcut = some c.addr →
    ∀ t ∈ vs, t.shortcut = some c.addr

include post out

theorem Forecast.packet_run (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (mc : c ∈ y.cuts b) (mz : z ∈ x.cuts b)
    (addr : c.addr = z.addr) (left : c.left = z.left) (right : c.right = z.right)
    (clipped : a.pivot.shortcut = some c.addr → ∀ t ∈ vs, t.shortcut = some c.addr) :
    ∀ᶠ τ in levels, PacketRun τ (y.lane b) lo a.pivot hi vs c ∧ ordered τ (y.lane b) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨_,_,_,span⟩ := out.span
  filter_upwards [post.tests edit, out.exact, TieBookWrapper.padded edit.pivot.2.2.2 G]
    with τ spec data pad
  obtain ⟨view,tst,fresh⟩ := spec
  obtain ⟨geom,src,own⟩ := data b
  have inc := (BaseChain.of_canonical (pad.legal.side_canonical b)).increasing
  rw [←src,List.pairwise_map] at inc
  have vert (q) (m : q ∈ y.lane b) : q.eval τ ∈ upperVertices ((painted τ J G).side b).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←src];exact List.mem_map_of_mem m
  obtain ⟨k,ev,_⟩ := cut_eval tst.direction mz
  have eval : c.symbolic.evalOption τ = some k := by
    simpa only [Cut.symbolic,left,right] using ev
  have test (q) (m : q ∈ y.lane b) : q.shortcut = some c.addr ↔ high τ k q := by
    rw [own _ m c mc,Above,eval]
    simp [high,abscissa,Loc.eval]
  refine ⟨⟨?_,?_,clipped⟩,inc⟩
  · intro t mt hit
    have above := (test t (by simp [span,mt])).mp hit
    have m : t.eval τ ∈ view.patch := by
      rw [SpliceView.patch,fresh,←pts]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_map_of_mem mt : t.point ∈ vs.map Loc.point)))
    have found := tst.sufficient live.graph geom.shrink m mz ev above
    have tags := (covers_address ..).mp (List.mem_map_of_mem (f:=Prod.fst) found)
    have word_eq (v) (mv : v ∈ [lo,a.pivot,hi]) :
        word (choiceOf x v) = .ptr z.addr ↔ v.shortcut = some c.addr := by
      rw [choice_word live.graph (inAll (tst.lane mv)),addr]
      cases v.shortcut <;> simp [optPtr]
    change word (choiceOf x lo) = .ptr z.addr ∨ word (choiceOf x a.pivot) = .ptr z.addr ∨
      word (choiceOf x hi) = .ptr z.addr at tags
    rwa [word_eq lo (by simp),word_eq a.pivot (by simp),word_eq hi (by simp)] at tags
  intro v mv w mw q mq hv hw lq qr
  exact (test q mq).mpr (SpliceView.above_intermediate k lq qr (vert _ mv).1
    (vert _ mw).1 (vert _ mq) (le_of_lt ((test _ mv).mp hv)) (le_of_lt ((test _ mw).mp hw)))

theorem Forecast.chord_guards (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs) (chords : Chords x b) :
    RetainedGuards x y b a.pivot vs := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  constructor
  · intro c mc q m _
    obtain ⟨z,mz,_,left,right⟩ := out.cuts b c mc
    obtain ⟨l,r⟩ := chords z (retained_mem.mp mz).1
    simp only [left,right,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact l
    exact r
  intro c mc hit t mt
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts b c mc
  have old := (retained_mem.mp mz).1
  obtain ⟨_,_,_,span⟩ := out.span
  obtain ⟨τ,⟨view,tst,fresh⟩,data,pad⟩ := ((post.tests edit).and
    (out.exact.and (TieBookWrapper.padded edit.pivot.2.2.1 K))).exists
  obtain ⟨k,ev,high⟩ := (tst.direction.owners _ (tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi]))
    _ old).mp (hit.trans (congrArg some addr))
  obtain ⟨_,_,ml,mr⟩ := cut_vertices live.graph tst.direction pad.legal chords old ev
  have mem : t.eval τ ∈ view.fresh := by
    rw [fresh,←pts]
    exact List.mem_map_of_mem (List.mem_map_of_mem mt : t.point ∈ vs.map Loc.point)
  refine ((data b).2.2 t (by simp [span,mt]) c mc).mpr ⟨k,?_,?_⟩
  · simpa only [Cut.symbolic,left,right] using ev
  exact spans_fresh tst.valid ml mr (by rw [tst.old];exact high) _ mem

end DCH.Unified.Merger.SpineFront
