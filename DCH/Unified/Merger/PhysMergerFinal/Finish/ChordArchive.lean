module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordPaint
import Mathlib.Tactic

/-! Apply the changed locator marks to every reference in the archive.
No site, splitter, hit list, owner or hull pointer is rewritten. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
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

variable {x : Data} {b : Bool} {u : Cut} {a : BoundRec} {z : SiteData} {q : Line}

def paintLine (i : ℕ) (vs : List Loc) (q : Line) : Line :=
  {q with
    a := paint i vs q.a, b := paint i vs q.b,
    hitA := q.hitA.map (paint i vs), hitB := q.hitB.map (paint i vs)}

def paintBound (i : ℕ) (vs : List Loc) (a : BoundRec) : BoundRec :=
  {a with vertex := paint i vs a.vertex, line := a.line.map (paintLine i vs)}

def paintOwner (i : ℕ) (vs : List Loc) (o : OwnerRec) : OwnerRec :=
  {o with
    left := paint i vs o.left, right := paint i vs o.right,
    leftSrc := paint i vs o.leftSrc, rightSrc := paint i vs o.rightSrc}

def paintSite (i : ℕ) (vs : List Loc) (z : SiteData) : SiteData :=
  {z with
    lo := paintBound i vs z.lo, hi := paintBound i vs z.hi,
    owner := z.owner.map (paintOwner i vs), inner := z.inner.map (paint i vs)}

def augment (d : Bool) (c : Cut) (vs : List Loc) (x : Data) : Data :=
  {x with
    lane := fun b => (x.lane b).map (paint c.addr vs)
    archive := fun b => (x.archive b).map (paintSite c.addr vs)
    presentation := some (fun b => (x.serial b).map (paintSite c.addr vs))
    cuts := fun b => (if d = b then [c] else []) ++ (x.cuts b).map (paintCut c.addr vs)
    hull := x.hull.map (paint c.addr vs)}

@[simp] theorem all_ : (augment d c vs x).all = x.all.map (paint c.addr vs) := by
  rw [Data.all,Data.all,List.map_append];rfl

@[simp] theorem both : (augment d c vs x).both = x.both.map (paintSite c.addr vs) := by
  rw [Data.both,Data.both,List.map_append];rfl

@[simp] theorem ordered_sites (b : Bool) :
    (augment d c vs x).serial b = (x.serial b).map (paintSite c.addr vs) := by
  rw [Data.serial]
  exact ite_eq_left ((x.serial_perm b).map (paintSite c.addr vs))

@[simp] theorem ids : (paintSite i vs z).ids = z.ids := by
  simp only [SiteData.ids,paintSite,paintBound,Option.map_map]
  rfl

@[simp] theorem entries : (paintSite i vs z).entries = z.entries := by
  simp only [SiteData.entries,paintSite,List.map_map]
  rfl

@[simp] theorem line_row : lineRow (paintLine i vs q) = lineRow q := by
  simp only [lineRow,paintLine,Option.map_map]
  rfl

@[simp] theorem bound_row (stop : Word) : boundRow (paintBound i vs a) stop = boundRow a stop := by
  simp only [boundRow,paintBound,Option.map_map]
  rfl

@[simp] theorem site_row (p q l r w : Word) :
    siteRow (paintSite i vs z) p q l r w = siteRow z p q l r w := by
  simp only [siteRow,paintSite,Option.map_map]
  rfl

theorem mem_cut (m : u ∈ x.cuts b) : paintCut c.addr vs u ∈ (augment d c vs x).cuts b :=
  List.mem_append_right _ (List.mem_map_of_mem m)

theorem mem_cut_any (m : u ∈ x.cuts false ++ x.cuts true) :
    paintCut c.addr vs u ∈ (augment d c vs x).cuts false ++ (augment d c vs x).cuts true :=
  List.mem_append.mpr ((List.mem_append.mp m).imp mem_cut mem_cut)

theorem mem_live (m : v ∈ x.all) : paint c.addr vs v ∈ (augment d c vs x).all := by
  rw [all_]
  exact List.mem_map_of_mem m

theorem hit_point (m : x.hitPoint v) : (augment d c vs x).hitPoint (paint c.addr vs v) := by
  rcases m with m | ⟨k,m,eq⟩
  · exact Or.inl (mem_live m)
  exact .inr ⟨_,mem_cut_any m,eq.imp (congrArg _) (congrArg _)⟩

theorem hit_source (m : x.hitSource q) : (augment d c vs x).hitSource (paintLine c.addr vs q) := by
  rcases m with ⟨nil,a⟩ | ⟨k,m,p,a⟩
  · refine .inl ⟨nil,?_⟩
    intro v mv
    obtain ⟨w,mw,rfl⟩ := Option.map_eq_some_iff.mp mv
    exact mem_live (a _ mw)
  refine .inr ⟨_,mem_cut_any m,p,?_⟩
  intro v mv
  obtain ⟨w,mw,rfl⟩ := Option.map_eq_some_iff.mp mv
  exact (a _ mw).imp (congrArg _) (congrArg _)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
