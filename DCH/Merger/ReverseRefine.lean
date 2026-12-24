module

public import DCH.Merger.ReestablishPayloads
public import DCH.Merger.ReverseBufferRead
import Mathlib.Tactic

/-! Ordinary Phase II refinement on the actual interval splitter. The
two ray shots start at the two child edge cursors of a single rank split.
The output list denotes the linked sequence, returned with its tail pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Band" => StoredBand S T H
local notation "Ev" => PhaseEvent S T H
local notation "D" => UpperChain U
local notation "W" => sharpWindows S U
local notation "sorted" => upperChain_increasing U

/-- Every pivot here is known to be interior. An equal pair of
columns returns the empty sequence. A paused query allocates and
links one continuation record. A cut allocates the two child
descriptors and a selected point with both ray hits. -/
inductive RefineOrdinary (U : Finset Point) : (p q : End) → PayloadState S →
    AlignedArray (UpperChain U) p.point.1 q.point.1 → List Band → ℕ → Prop
  | empty (p q : End) (s : PayloadState S) (a : AlignedArray (UpperChain U) p.point.1 q.point.1)
      (same : p.point.1=q.point.1) : RefineOrdinary U p q s a [] 2
  | pause {p q : End} {s : PayloadState S} (a : AlignedArray (UpperChain U) p.point.1 q.point.1)
      (width : p.point.1<q.point.1) (f : PayloadQuery s p q) (stop : PayloadPause f) :
      RefineOrdinary U p q s a [.normal p q stop.saved] (f.answer.2+16)
  | cut {p q : End} {s : PayloadState S} (a : AlignedArray (UpperChain U) p.point.1 q.point.1)
      (f : PayloadQuery s p q) (pivot : PayloadPivot f)
      (c : Cert) (same : c.origin=pivot.row.p) (pos : c.origin.1∈Icc p.point.1 q.point.1)
      (width : p.point.1<q.point.1)
      (l : (shootArray (pivot.row.probe false) ((a.split (upperChain_increasing U) c.origin.1 pos).left.cursor true)).point=some c.left)
      (r : (shootArray (pivot.row.probe true) ((a.split (upperChain_increasing U) c.origin.1 pos).right.cursor false)).point=some c.right)
      (left : RefineOrdinary U p (.selected c) (.fresh pivot.left) (a.split (upperChain_increasing U) c.origin.1 pos).left F m)
      (right : RefineOrdinary U (.selected c) q (.fresh pivot.right) (a.split (upperChain_increasing U) c.origin.1 pos).right G n) :
      RefineOrdinary U p q s a (F++G) (f.answer.2+(a.split (upperChain_increasing U) c.origin.1 pos).work+
        (shootArray (pivot.row.probe false) ((a.split (upperChain_increasing U) c.origin.1 pos).left.cursor true)).tests+
        (shootArray (pivot.row.probe true) ((a.split (upperChain_increasing U) c.origin.1 pos).right.cursor false)).tests+m+n+36)

variable {p q : SiteEnd S T H} {state : PayloadState S} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {work : ℕ}
local notation "AA" => AlignedArray D (Prod.fst (SiteEnd.point p)) (Prod.fst (SiteEnd.point q))

def NoInversion (bs : List Band) : Prop := ∀e g,StoredBand.inverted e g∉bs

theorem KeptPayloads.ordinary {cells : HeldSites tab p q} (held : KeptPayloads tab bs cells) :
    NoInversion bs := by
  induction held with
  | nil => simp [NoInversion]
  | cons _ _ ih => intro e g; simp [ih e g]

theorem shoot_pair (a : AA) (v : SiteInput S) (c : Cert)
    (ok : (PhaseEvent.selected p.point.1 q.point.1 v c).Realized W)
    (pos : c.origin.1∈Icc p.point.1 q.point.1) :
    let cut := a.split sorted c.origin.1 pos
    let l := shootArray (v.probe false) (cut.left.cursor true)
    let r := shootArray (v.probe true) (cut.right.cursor false)
    l.point=some c.left ∧ r.point=some c.right ∧
      l.tests+r.tests=(PhaseEvent.selected p.point.1 q.point.1 v c).work W := by
  let cut := a.split sorted c.origin.1 pos
  have hl := shootArray_exact (v.probe false) (cut.left.cursor true)
  have hr := shootArray_exact (v.probe true) (cut.right.cursor false)
  rw [cut.left.cursor_items sorted true] at hl
  rw [cut.right.cursor_items sorted false] at hr
  simp only [↓reduceIte,Bool.false_eq_true] at hl hr
  have hl := hl.trans (congrArg (fun z => shoot (v.probe false) (sharpWindow D sorted p.point.1 z).middle.reverse)
    (congrArg Prod.fst ok.1))
  have hr := hr.trans (congrArg (fun z => shoot (v.probe true) (sharpWindow D sorted z q.point.1).middle)
    (congrArg Prod.fst ok.1))
  exact ⟨(congrArg Shot.point hl).trans ok.2.1,(congrArg Shot.point hr).trans ok.2.2.1,
    congrArg₂ Nat.add (congrArg Shot.tests hl) (congrArg Shot.tests hr)⟩


/-- The tree issued by the certificate proof can be replayed with
no equality scans. An inversion in the tree would have produced an
inverted cell, which the held reverse archive excludes. -/
theorem refine_ordinary {log : RecordedEvents W p q state es}
    (out : log.Output bs work) (held : NoInversion bs) (valid : ∀e∈es,e.Realized W) (a : AA) :
    ∃time,RefineOrdinary U p q state a bs time ∧
      time≤work+(es.map (PhaseEvent.work W)).sum+65*es.length+16+a.credit := by
  induction log generalizing bs work with
  | stop p q s =>
    rcases out with ⟨same,rfl,rfl⟩|⟨f,pause,ordered,_,rfl,rfl⟩
    · exact ⟨_,.empty p q s a same,by omega⟩
    · exact ⟨_,.pause a ordered.1 f pause,by omega⟩
  | @inverted _ _ _ _ _ _ i e g _ _ _ _ _ =>
    obtain ⟨front,back,m,n,_,_,rfl,_⟩ := out
    exact (held e g (List.mem_append_right _ List.mem_cons_self)).elim
  | @selected s p q F G f pivot c same l r _ _ il ir =>
    obtain ⟨front,back,m,n,lf,rf,rfl,rfl⟩ := out
    have pos : c.origin.1∈Icc p.point.1 q.point.1 := ⟨l.1.le,r.1.le⟩
    let cut := a.split sorted c.origin.1 pos
    have good := valid _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨h₁,h₂,paid⟩ := shoot_pair a pivot.row c good pos
    obtain ⟨t₁,one,bill₁⟩ := il lf (fun e g hit => held e g (List.mem_append_left _ hit))
      (fun e h => valid e (List.mem_append_left _ h)) cut.left
    obtain ⟨t₂,two,bill₂⟩ := ir rf (fun e g hit => held e g (List.mem_append_right _ hit))
      (fun e h => valid e (List.mem_append_right _ (.tail _ h))) cut.right
    refine ⟨_,.cut a f pivot c same pos (l.1.trans r.1) h₁ h₂ one two,?_⟩
    have credit := a.cut_cost sorted pos
    dsimp only [cut,SiteEnd.point] at credit paid bill₁ bill₂ ⊢
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,List.length_cons]
    omega

end DCH.Merger.Reestablish
