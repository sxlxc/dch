module

public import DCH.Merger.ApplyShortcutCursor
public import DCH.Merger.SpliceColumnCore
public import DCH.Merger.ReestablishBuffer
import Mathlib.Tactic

/-! Stitch the locally clipped roof to its two retained exterior
vertices. The strict scan removes a guard when a shortcut continues
straight past it. Only the computed local roof and two sentinels are read. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView Reestablish
open scoped Classical

theorem scan_window {D : Finset Point} {P M Q : List Point} (split : UpperChain D=P++M++Q)
    (inputs : List Point) (ordered : inputs.Pairwise (fun a b => a.1≤b.1))
    (all_ : ∀p∈M,p∈inputs) (sound : ∀p∈inputs,p∈upperClosure D) (width : ∀p∈inputs,Spans M p.1) :
    (Scan.build inputs).1=M := by
  have canonical := window_canonical split
  have forward : upperClosure inputs.toFinset⊆upperClosure M.toFinset := by
    apply upperClosure_min;intro p hp
    have span := width p (List.mem_toFinset.mp hp)
    rw [closure_iff_roof,canonical,window_height split span]
    exact ⟨span,(closure_iff_roof.mp (sound p (List.mem_toFinset.mp hp))).2⟩
  have back : upperClosure M.toFinset⊆upperClosure inputs.toFinset :=
    upperClosure_mono (fun p hp => List.mem_toFinset.mpr (all_ p (List.mem_toFinset.mp hp)))
  exact (Scan.build_correct ordered).trans ((chain_eq_closure (Subset.antisymm forward back)).trans canonical)

def leftPart (L : List Point) (x : ℝ) := L.filter (fun p => decide (p.1<x))
def centerPart (L : List Point) (lo hi : ℝ) := L.filter (fun p => decide (p.1∈Icc lo hi))
def rightPart (L : List Point) (x : ℝ) := L.filter (fun p => decide (x<p.1))

theorem sorted_eq {xs ys : List Point} (order : xs.Pairwise (fun x y => x.1<y.1))
    (other : ys.Pairwise (fun x y => x.1<y.1)) (mem : ∀p,p∈xs ↔ p∈ys) : xs=ys := by
  have nd {l : List Point} (increasing : l.Pairwise (fun x y => x.1<y.1)) : l.Nodup :=
    increasing.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  exact ((List.perm_ext_iff_of_nodup (nd order) (nd other)).mpr mem).eq_of_pairwise
    (fun _ _ _ _ a b => (a.asymm b).elim) order other

theorem column_partition (L : List Point) (order : L.Pairwise (fun x y => x.1<y.1)) {lo hi : ℝ} (le : lo≤hi) :
    L=leftPart L lo++centerPart L lo hi++rightPart L hi := by
  apply sorted_eq order
  · simp only [List.pairwise_append]
    refine ⟨⟨order.filter _,order.filter _,?_⟩,order.filter _,?_⟩
    · intro a am b bm
      exact (of_decide_eq_true (List.mem_filter.mp am).2).trans_le (of_decide_eq_true (List.mem_filter.mp bm).2 : b.1∈Icc lo hi).1
    · intro a am b bm
      have high : hi<b.1 := of_decide_eq_true (List.mem_filter.mp bm).2
      rcases List.mem_append.mp am with m|m
      · exact (of_decide_eq_true (List.mem_filter.mp m).2 : a.1<lo).trans_le (le.trans high.le)
      · exact (of_decide_eq_true (List.mem_filter.mp m).2 : a.1∈Icc lo hi).2.trans_lt high
  · intro p;simp only [leftPart,centerPart,rightPart,List.mem_append,List.mem_filter,decide_eq_true_eq,mem_Icc]
    grind

/-- The exterior streams start strictly outside the two edited guard
columns. The left stream points toward decreasing columns. -/
structure Wings (D : Finset Point) (lo hi : ℝ) where
  left : List Point
  right : List Point
  before : left.reverse=leftPart (UpperChain D) lo
  after_ : right=rightPart (UpperChain D) hi

theorem Wings.transport {V U H} {v : SpliceView} (edit : v.Valid V U) {l r : Point}
    (lp : v.leftEnd=some l) (rp : v.rightEnd=some r) (w : Wings (discretize V H) l.1 r.1) :
    w.left.reverse=leftPart (UpperChain (discretize U H)) l.1 ∧ w.right=rightPart (UpperChain (discretize U H)) r.1 := by
  have same (x : Point) (off : v.Outside x.1) :
      x∈UpperChain (discretize V H) ↔ x∈UpperChain (discretize U H) := by
    simpa only [mem_upperChain,upperVertices,ClippedChain,discretize_exact] using edit.outside_vertex H off
  rw [w.before,w.after_]
  constructor <;> apply sorted_eq ((upperChain_increasing _).filter _) ((upperChain_increasing _).filter _) <;> intro p
  · simp only [List.mem_filter,decide_eq_true_eq];exact and_congr_left fun h => same p (.inl ⟨l,lp,h⟩)
  · simp only [List.mem_filter,decide_eq_true_eq];exact and_congr_left fun h => same p (.inr ⟨r,rp,h⟩)

def Wings.samples {D lo hi} (w : Wings D lo hi) (core : List Point) :=
  w.left.head?.toList++core++w.right.head?.toList

theorem Wings.stitch {D lo hi} (w : Wings D lo hi) (ordered : lo≤hi) (core : List Point)
    (asc : core.Pairwise (fun x y => x.1<y.1)) (width : ∀p∈core,p.1∈Icc lo hi) (sound : ∀p∈core,p∈upperClosure D)
    (covers : ∀p∈UpperChain D,p.1∈Icc lo hi → p∈core) :
    (Scan.build (w.samples core)).1=w.left.head?.toList++centerPart (UpperChain D) lo hi++w.right.head?.toList := by
  let P := w.left.reverse
  let M := centerPart (UpperChain D) lo hi
  let Q := w.right
  let seg := P.getLast?.toList++M++Q.head?.toList
  have cut : UpperChain D=P++M++Q := by rw [show P=leftPart (UpperChain D) lo from w.before,show Q=rightPart (UpperChain D) hi from w.after_];exact column_partition _ (upperChain_increasing D) ordered
  have first (p : Point) (m : p∈P) : p∈UpperChain D ∧ p.1<lo := by simpa [P,w.before,leftPart] using m
  have last (p : Point) (m : p∈Q) : p∈UpperChain D ∧ hi<p.1 := by simpa [Q,w.after_,rightPart] using m
  have out := upperChain_increasing D
  rw [cut] at out
  have L (p : Point) (m : p∈P.getLast?.toList) := first _ (List.mem_of_mem_getLast? (Option.mem_toList.mp m))
  have R (p : Point) (m : p∈Q.head?.toList) := last _ (List.mem_of_mem_head? (Option.mem_toList.mp m))
  have repr : w.left.head?=P.getLast? := by simp [P]
  have spec : w.samples core=P.getLast?.toList++core++Q.head?.toList := by simp only [samples,repr,Q]
  have mem (p : Point) (hit : p∈UpperChain D) : p∈upperClosure D := subset_upperClosure _ (upperVertices_subset _ (mem_upperChain.mp hit))
  obtain ⟨pre,post,ex⟩ := Reestablish.adjacent_repr P M Q
  rw [repr]
  apply scan_window (cut.trans ex) (w.samples core)
  · rw [spec];simp only [List.pairwise_append]
    have orderedOption (o : Option Point) : o.toList.Pairwise (fun x y => x.1≤y.1) := by cases o <;> simp
    refine ⟨⟨orderedOption _,asc.imp (fun h => h.le),fun p pm q qm => (L p pm).2.le.trans (width q qm).1⟩,
      orderedOption _,?_⟩
    intro a ha b hb;rcases List.mem_append.mp ha with m|m
    · exact (L a m).2.le.trans (ordered.trans (R b hb).2.le)
    · exact (width a m).2.trans (R b hb).2.le
  · intro p hm;rw [spec]
    simp only [List.mem_append] at hm ⊢
    exact hm.imp_left (Or.imp_right (fun h => covers p (List.mem_filter.mp h).1 (of_decide_eq_true (List.mem_filter.mp h).2)))
  · intro p m;rw [spec] at m
    rcases List.mem_append.mp m with m|m
    · exact (List.mem_append.mp m).elim (fun h => mem _ (L _ h).1) (sound p)
    · exact mem _ (R _ m).1
  · intro p m;rw [spec] at m
    have self (inc : p∈seg) : Spans seg p.1 := ⟨⟨p,inc,le_rfl⟩,p,inc,le_rfl⟩
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · exact self (List.mem_append_left _ (List.mem_append_left _ m))
      · exact Reestablish.local_span (fun z h => (first z h).2.le) (fun z h => (last z h).2)
          (List.pairwise_append.mp (List.pairwise_append.mp out).1).1 (width p m) (cut ▸ (closure_iff_roof.mp (sound p m)).1)
    · exact self (List.mem_append_right _ m)


end DCH.Merger.ApplyShortcuts
