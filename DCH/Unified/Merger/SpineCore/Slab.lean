module
public import DCH.Unified.Merger.SpineCore.Exterior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow DisjointCoreFront Overlay Historical PhysMergerStep
open DCH.JoinDelete.Physical (Directory)

variable {x : Data} {g h : Heap} {c : Columns} {τ : Params} {b flip : Bool}
  {A I J : Inputs} {K G : Finset Point} {u : Name} {p : Point} {xs : List Point}
  {a : Anchors} {lo hi : Loc} {view : SpliceView} {D : Directory} {r k : ℕ}

def clean (x : Data) (rows : List (Bool × SiteData)) (pivot : Loc) :=
  ∀ d, ∀ z ∈ x.archive d, z.owner = none → z ∉ rows.map Prod.snd →
    z.lo.vertex ≠ pivot ∧ z.hi.vertex ≠ pivot ∧ pivot ∉ z.inner

theorem clean_slab (a' : SpineOverlay x g h)
    (geo : Geometry τ (painted τ I K) x h c)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (w : History.GuardAt τ I J K G b x a lo hi view)
    (pivot : a.pivot.eval τ = view.old)
    (visible : view.old ∈ upperVertices (((painted τ J G).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point)) :
    ∃ rows, Slab x b c w rows ∧ clean x rows a.pivot := by
  have fw := geo.bounds b
  have bw := geo.bounds (!b)
  rw [same] at fw
  rw [Bool.not_not,same] at bw
  obtain ⟨rows,slab⟩ := slab_exists a' geo.order fw bw w visible
  refine ⟨rows,slab,?_⟩
  intro d z m plain out
  have mem : z ∈ History.plain x d := List.mem_filter.mpr ⟨Data.mem_serial.mpr m,by simp [plain]⟩
  have safe : Avoids τ view.old z := by
    by_cases e : d = b
    · subst d
      have n : z ∈ spine x := (List.mem_filter.mp ((a'.streams b).symm ▸ mem :
        z ∈ (spine x).filter (fun z => z.polarity == b))).1
      obtain ⟨pre,post,cut⟩ := slab.contiguous
      have rest : z ∈ pre ++ post := by
        rw [cut] at n
        simpa [out] using n
      exact reverse_safe w mem bw (geo.order.width _ n)
        (slab.tiles.exterior (w.faces.left.trans w.faces.right) geo.order cut rest)
    have diff : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    exact forward_safe w (diff ▸ mem)
  rw [←pivot] at safe
  exact ⟨fun e => safe.1 (congrArg (Loc.eval τ) e),
    fun e => safe.2.1 (congrArg (Loc.eval τ) e),fun n => safe.2.2 (List.mem_map_of_mem n)⟩


/-- The graph which carries the credit of this call. Retaining this
witness avoids assuming uniqueness of a stored splitter potential. -/
def AtGraph (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name)
    (k : ℕ) (h : Heap) (x : Data) : Prop :=
  ∃ base tab g, LiveGraph x r base g tab ∧ Logical x I K u ∧ Bases D I x g ∧
    k = charge I x ∧ SpineOverlay x g h ∧ h.lookup r = some (headerRow x)

theorem AtGraph.rep {k : ℕ} (at_ : AtGraph D r I K u k h x) : SpineCoreRep D r I K u k h :=
  ⟨x,at_⟩

theorem slab_of_edit_at {x : Data} (at_ : SpineCore.AtGraph D r I K u k h x)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ g a lo hi, (∃ base tab, LiveGraph x r base g tab) ∧ h.lookup r = some (headerRow x) ∧
      SpineOverlay x g h ∧ Logical x I K u ∧ DisjointCoreFront.Neighbors x b a lo hi ∧
      a.pivot.addr = u p ∧ ∀ᶠ τ in levels,
      ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
        view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
        ∃ (w : History.GuardAt τ I J K G b x a lo hi view) (c : Columns),
          Geometry τ (painted τ I K) x h c ∧
          Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
            ((painted τ J G).side b).toFinset) ∧
          ∃ rows, Slab x b c w rows ∧ clean x rows a.pivot := by
  obtain ⟨base,tab,g,live,logic,dir,_,overlay,hdr⟩ := at_
  have oldDir : Bases D I x base := ⟨fun q m n => dir.outside q m
    (Finmap.mem_keys.mpr (live.placed.old (Finmap.mem_keys.mp n))),dir.inj,dir.realBase⟩
  obtain ⟨a,pos,_,addr,pt,_⟩ := locate_pivot live.graph logic oldDir edit.pivot.1 edit.pivot.2.1
  obtain ⟨lo,hi,near⟩ := locate_neighbors logic pos edit pt
  refine ⟨g,a,lo,hi,⟨base,tab,live⟩,hdr,overlay,logic,near,addr,?_⟩
  have pivot (t) : a.pivot.eval t = TieBookWrapper.winner t I K p := by
    rw [Loc.eval,pt,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  have guard : ∀ᶠ τ in levels, History.Bracketed τ I J K G b flip p xs x a lo hi := by
    refine History.bracketed_of_history live.graph logic edit ?_ (Eventually.of_forall pivot)
    filter_upwards [logic.cert,edit.geometry] with t cert call
    obtain ⟨step,gone,_⟩ := call
    rw [←pivot t] at step gone
    exact CutList.makeView (cert.directions b) near.span step gone
  filter_upwards [logic.cert,edit.geometry,guard,overlay.geometry] with τ cert call window geo
  obtain ⟨same,view,old,fresh,⟨w⟩⟩ := window
  obtain ⟨c,geom⟩ := geo _ cert
  refine ⟨view,old,fresh,w,c,geom,w.fringe_iff.mpr (w.spaced_of_core cert same),
    clean_slab overlay geom same w ((pivot τ).trans old.symm) ?_⟩
  rw [←same,old]
  cases b
  · rw [Finset.union_comm];exact mem_upperChain.mp call.1.edit.exposed
  exact mem_upperChain.mp call.1.edit.exposed

theorem slab_of_edit (rep : SpineCoreRep D r I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ x g a lo hi, (∃ base tab, LiveGraph x r base g tab) ∧ h.lookup r = some (headerRow x) ∧
      SpineOverlay x g h ∧ Logical x I K u ∧ DisjointCoreFront.Neighbors x b a lo hi ∧
      a.pivot.addr = u p ∧ ∀ᶠ τ in levels,
      ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
        view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
        ∃ (w : History.GuardAt τ I J K G b x a lo hi view) (c : Columns),
          Geometry τ (painted τ I K) x h c ∧
          Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
            ((painted τ J G).side b).toFinset) ∧
          ∃ rows, Slab x b c w rows ∧ clean x rows a.pivot := by
  obtain ⟨x,at_⟩ := rep.layout
  exact ⟨x,slab_of_edit_at (show AtGraph D r I K u k h x from at_) edit⟩

end DCH.Unified.Merger.SpineCore
