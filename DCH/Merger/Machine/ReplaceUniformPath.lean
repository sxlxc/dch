module

public import DCH.Merger.Machine.ReplaceUniformProjection
public import DCH.Merger.Machine.ReplaceAugmentPath
import Mathlib.Tactic

/-! Recover the exact zero, one or two bordered calls in a measured public
replacement. The intermediate state includes its tag fields. A priority
change hands its result and the single reported handle to the next call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Specialized (Setting)
open Augment (Invocation Covered TraceForm)
open Labelled (Allowed Core Stored Shape)
open PaperReplace.Extended (Domain)
open scoped Classical

/-- A raw call as seen from both its actual labelled cores. The underlying
inputs of either core are padded, then painted with its own priorities. -/
structure Tags (s : Setting) (A : Finset Point) (b : Core s.inner) (a : Invocation s)
    (z : Core s.inner) (I Y : Inputs) (H K : Finset Point) (loc next : LocatorTable)
    (p : Point) : Prop where
  prior : I.points⊆A
  later : Y.points⊆A
  allowed : Allowed (s.outer.full s.domain) (s.outer.pad I)
  renewed : Allowed (s.outer.full s.domain) (s.outer.pad Y)
  stored : Stored s.code b (s.outer.pad I) H loc
  returned : Stored s.code z (s.outer.pad Y) K next
  handle : a.id=loc.locate p
  removed : p∉a.packet
  legal : LegalReplace (s.code.paint H (s.outer.pad I)) a.d p a.packet
  effect : (s.code.paint H (s.outer.pad I)).replace a.d p a.packet=s.code.paint K (s.outer.pad Y)

structure Step (P : Augment.Meter) (s : Setting) (A : Finset Point)
    (b : Core s.inner) (a : Invocation s) (z : Core s.inner) : Prop where
  run : (Bordered.ops s.inner).replace b.raw a.d a.id a.packet a.out
  charged : P.charged s b.raw a.d a.id a.packet a.out a.fee
  state : z.raw=a.out.state
  tags : ∃I Y H K loc next p,Tags s A b a z I Y H K loc next p

inductive Tagged (P : Augment.Meter) (s : Setting) (A : Finset Point) :
    Core s.inner → List (Invocation s) → Core s.inner → Prop where
  | nil {b} : Tagged P s A b [] b
  | cons {b u z a xs} (step : Step P s A b a u) (tail : Tagged P s A u xs z) :
      Tagged P s A b (a::xs) z

variable {P : Augment.Meter} {s : Setting} {A H K : Finset Point} {I Y : Inputs}
  {loc next : LocatorTable} {p : Point} {d : Bool} {L : List Point}
  {b z : Core s.inner} {a : Invocation s} {xs : List (Invocation s)}

theorem Tags.domain (t : Tags s A b a z I Y H K loc next p) :
    Domain s.code.domain (s.code.paint H (s.outer.pad I)) :=
  t.allowed.domain s.code H

theorem Tags.after (t : Tags s A b a z I Y H K loc next p) :
    Domain s.code.domain ((s.code.paint H (s.outer.pad I)).replace a.d p a.packet) :=
  t.effect.symm ▸ t.renewed.domain s.code K

theorem Tagged.path (trace : Tagged P s A b xs z) :
    Augment.Path P s b.raw xs z.raw := by
  induction trace with
  | nil => exact .nil
  | cons step _ ih => exact .cons step.run step.charged (step.state ▸ ih)

theorem Tagged.member (trace : Tagged P s A b xs z) (mem : a∈xs) :
    ∃u v,Step P s A u a v := by
  induction trace with
  | nil => simp at mem
  | cons step _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,_,step⟩
    exact ih m

private theorem strike {id k : ℕ} {ms given : List Tie.Mark} {packet : List Point}
    {out : CallResult (Core s.inner)} (old : Covered s A I) (new_ : Covered s A Y)
    (form : Shape s.code I H d p ms Y K) (valid : Stored s.code b I H loc)
    (pay : Augment.Strike P s b d id given packet out k)
    (owner : id=loc.locate (s.code.top I H p)) (marks : given=ms) (pack : packet=ms.map s.code.send) :
    ∃r,Step P s A b ⟨d,id,packet,r,k⟩ out.state ∧ r.output=out.output ∧ r.time≤out.time := by
  subst id given packet
  obtain ⟨next,done⟩ := Labelled.Strike.correct s.cover form valid pay.run
  obtain ⟨r,run,rfl,charged⟩ := pay
  obtain ⟨U,prior,rfl⟩ := old
  obtain ⟨V,later,rfl⟩ := new_
  exact ⟨r,⟨run,charged,rfl,U,V,H,K,loc,next,_,prior,later,form.old,form.now,valid,
    done.valid,rfl,form.removed,form.legal,form.effect⟩,rfl,
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩

local notation "after_" => Inputs.replace I d p L
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top (Setting.code s) I H p)
local notation "range_" => Rim.Frame.full (Setting.outer s) (Setting.domain s)

private theorem patch {out : CallResult (Core s.inner)} {k : ℕ}
    (old : Covered s A I) (new_ : Covered s A after_) (ok : Allowed range_ I)
    (bits : Tie.Flags I H) (valid : Stored s.code b I H loc)
    (edit : LegalReplace I d p L) (next_ : Allowed range_ after_) (gone : p∉L)
    (pay : Augment.Patch P s b d handle_ L out k) :
    ∃xs,Tagged P s A b xs out.state ∧ (xs.map Invocation.fee).sum=k ∧
      TraceForm s d L xs ∧ (xs.map (fun a => a.out.time)).sum≤out.time := by
  obtain ⟨gate,raw,i,j,lower,high,rfl,rfl⟩ := pay
  have form := Labelled.patch_form s.code ok bits edit next_ gone
  obtain ⟨_,owner⟩ := lower.run.correct s.cover ok bits valid edit
  obtain ⟨r,final,_,lastTime⟩ := strike old new_ form owner.valid high owner.owner
    (by rw [(Labelled.load_spec ..).1]) (by rw [(Labelled.load_spec ..).1,Labelled.mapped])
  cases lower with
  | same =>
    let last : Invocation s := ⟨d,handle_,(Labelled.load s.code d L).ret.2,r,j⟩
    refine ⟨[last],.cons final .nil,by simp [last],.inr ⟨last,rfl,rfl,.inl rfl⟩,?_⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,last,
      Labelled.spliceResult]
    omega
  | @lower prev next i test firstCall one =>
    obtain ⟨side,site⟩ := Labelled.owner_read s.cover ok valid edit.exposed
    have initial := Labelled.lower_form s.code ok bits edit (fun eq => test (side.trans eq))
    obtain ⟨q,start,output,firstTime⟩ := strike old old initial valid firstCall rfl
      (by rw [site]) (by rw [site];rfl)
    let first : Invocation s := ⟨false,handle_,[s.code.lower (b.find handle_).ret.pt],q,i⟩
    let last : Invocation s := ⟨d,next,(Labelled.load s.code d L).ret.2,r,j⟩
    refine ⟨[first,last],.cons start (.cons final .nil),by simp [first,last],
      .inr ⟨last,rfl,rfl,.inr ⟨first,rfl,rfl,output.trans one,rfl⟩⟩,?_⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,first,last,
      Labelled.spliceResult,Labelled.forwarded]
    omega

variable {v : Concrete s} {name : Point → ℕ} {ans : CallResult (Concrete s)} {k : ℕ}

private theorem labelled (old : Covered s A I) (new_ : Covered s A after_)
    (ok : Allowed range_ I) (managed : Labelled.Managed s.code v I name)
    (edit : LegalReplace I d p L) (next_ : Allowed range_ after_)
    (paid : P.Added s v d (name p) L ans k) :
    ∃xs,Tagged P s A v.core xs ans.state.core ∧ (xs.map Invocation.fee).sum=k ∧
      TraceForm s d L xs ∧ (xs.map (fun a => a.out.time)).sum≤ans.time := by
  obtain ⟨H,loc,bits,stored,links⟩ := managed
  have found := Labelled.entry_value ok edit (C:=s.code) (H:=H) (loc:=loc) (v:=v) links
  cases paid with
  | same => exact ⟨[],.nil,rfl,.inl rfl,Nat.zero_le _⟩
  | @edit q ref k out lookup action =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    obtain ⟨pointer,gone⟩ := Prod.mk.inj lookup.2
    subst ref
    obtain ⟨xs,trace,fee,form,time⟩ :=
      patch old new_ ok bits stored edit next_ (of_decide_eq_false gone) action
    exact ⟨xs,trace,fee,form,time.trans (Nat.le_add_right _ _)⟩

variable {M : Meter} {w : State Online.scale} {out : CallResult (State Online.scale)}
local notation "scope_" => Inputs.points I ∪ Inputs.points (I.replace d p L)

/-- Strengthen the path of an added charge by retaining each intermediate
labelled core. Both the initial and returned cores are actual views. -/
theorem Projected.path {m : s∈w.support} {n : s∈out.state.support}
    (proj : Projected M I d p L loc w out s m n ans k) (P : Augment.Meter)
    (same : M.added=P.Added) (ok : I.Legal) (edit : LegalReplace I d p L) :
    ∃xs,Tagged P s scope_ (w.view s m).core xs (out.state.view s n).core ∧
      (xs.map Invocation.fee).sum=k ∧ TraceForm s d L xs ∧
      (xs.map (fun a => a.out.time)).sum≤ans.time := by
  have paid := proj.added
  obtain ⟨idx,managed,matchName⟩ := proj.valid
  rw [same,matchName p edit.exposed] at paid
  have old : Covered s scope_ (s.outer.pad I) := ⟨I,Finset.subset_union_left,rfl⟩
  have new_ : Covered s scope_ (s.outer.pad after_) := ⟨_,Finset.subset_union_right,rfl⟩
  have allowed := Specialized.allowed proj.after edit.result
  rw [←s.bracket.commute proj.domain edit.present L] at new_ allowed
  rw [←proj.state]
  exact labelled old new_ (Specialized.allowed proj.domain ok) managed
    (s.bracket.edit proj.domain proj.after edit) allowed paid

/-- Project an arbitrary admitted Replace execution on either input to all
of its raw invocations with their exact work, fees and stored tags. -/
theorem project_path (P : Augment.Meter) (same : M.added=P.Added)
    (ready : Rep w I loc) (edit : LegalReplace I d p L)
    (run : (ops M).replace w d (loc.locate p) L out) (n : s∈out.state.support) :
    ∃m : s∈w.support,∃r k xs,Projected M I d p L loc w out s m n r k ∧
      Tagged P s scope_ (w.view s m).core xs (out.state.view s n).core ∧
      (xs.map Invocation.fee).sum=k ∧ TraceForm s d L xs ∧
      (xs.map (fun a => a.out.time)).sum≤r.time := by
  obtain ⟨m,r,k,proj⟩ := project_replace ready edit run n
  obtain ⟨xs,trace⟩ := proj.path P same ready.legal edit
  exact ⟨m,r,k,xs,proj,trace⟩

theorem Step.paid (step : Step P s A b a z)
    (prices : Augment.Prices s A (P.charged s) (P.extra s) P.rate) :
    a.fee+P.extra s z.raw≤P.extra s b.raw+P.rate*(1+a.packet.length) := by
  obtain ⟨I,Y,H,K,loc,next,p,t⟩ := step.tags
  have run := step.run
  have fee := step.charged
  rw [t.handle] at run fee
  rw [step.state]
  exact (prices I Y H K a.d p a.packet b.raw loc a.out t.prior t.later t.effect
    t.removed t.legal t.domain (t.renewed.domain s.code K) t.stored.ready run).2 a.fee fee

/-- The intermediate potential is exactly the one charged to the next
invocation, including on the two-step priority-transfer path. -/
theorem Tagged.paid (trace : Tagged P s A b xs z)
    (prices : Augment.Prices s A (P.charged s) (P.extra s) P.rate) :
    (xs.map Invocation.fee).sum+P.extra s z.raw≤P.extra s b.raw+
      P.rate*(xs.length+(xs.map (fun i => i.packet.length)).sum) := by
  induction trace with
  | nil => simp
  | @cons b u z a xs step _ ih =>
    have first := step.paid prices
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [show xs.length+1+(a.packet.length+(xs.map (fun i => i.packet.length)).sum)=
      (1+a.packet.length)+(xs.length+(xs.map (fun i => i.packet.length)).sum) by omega,
      Nat.mul_add P.rate (1+a.packet.length)]
    omega

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
