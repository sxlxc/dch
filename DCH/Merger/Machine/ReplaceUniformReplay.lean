module

public import DCH.Merger.Machine.ReplaceUniformWalk
import Mathlib.Tactic

/-! One concrete interpretation reproduces every measured operation of a finite sequence. At each step the replay contains the concrete run, the added work charged to that run, and the bound on its credit change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Filter
open Specialized (Setting)
open PaperReplace.Extended (Request finish budget)
open scoped Classical

local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))

variable {I : Inputs} {w : State Online.scale} {loc : LocatorTable} {M : Meter}
  {s : Setting} {out : CallResult (State Online.scale)}
variable {cs : List Request} {z : State Online.scale} {last : LocatorTable} {es : List Entry}

def receipt (M : Meter) (s : Setting) (i : ℕ) (r : CallResult (Concrete s)) (k : ℕ) : Entry :=
  ⟨i,r.output,r.time+k,r.peak+k,r.state.phi+M.extra s r.state,r.state.size⟩

theorem receipt_eq (i k : ℕ) (m : s∈out.state.support)
    (account : M.extra s (out.state.view s m)=extra M out.state) :
    receipt M s i (project out s m) k=record M i (charge out k) := by
  obtain ⟨credit,volume,_⟩ := out.state.uniform _ m
  simp only [receipt,project,record,charge,potential,account,credit,volume]

inductive Replay (M : Meter) (s : Setting) : Inputs → Concrete s → (Point → ℕ) → List Request →
    Concrete s → (Point → ℕ) → List Entry → Prop where
  | nil {I : Inputs} {w : Concrete s} {idx : Point → ℕ}
      (domain : I.points⊆s.domain) (ok : Specialized.rep s w I idx) :
      Replay M s I w idx [] w idx []
  | cons {I : Inputs} {w : Concrete s} {idx : Point → ℕ} {c : Request}
      {r : CallResult (Concrete s)} {k : ℕ} {cs : List Request} {z : Concrete s}
      {last : Point → ℕ} {es : List Entry}
      (domain : I.points⊆s.domain) (ok : Specialized.rep s w I idx)
      (legal : LegalReplace I c.side c.pivot c.fresh)
      (read : (Specialized.ops s).read w (idx c.pivot)=some c.pivot)
      (run : (Specialized.ops s).replace w c.side (idx c.pivot) c.fresh r)
      (post : Specialized.Returned s w I (c.apply I) idx c.fresh r)
      (added : M.added s w c.side (idx c.pivot) c.fresh r k)
      (paid : k+M.extra s r.state≤M.extra s w+M.rate*(1+c.fresh.length+r.output.length))
      (tail : Replay M s (c.apply I) r.state
        (Tie.Book.extend w.book.next idx (I.report (c.apply I))) cs z last es) :
      Replay M s I w idx (c::cs) z last (receipt M s (idx c.pivot) r k::es)

theorem Walk.replay (trace : Walk M I w loc cs z last es) :
    ∀ᶠ s in arena_, ∃a : s∈w.support, ∃b : s∈z.support,
      Replay M s I (w.view s a) loc.locate cs (z.view s b) last.locate es := by
  induction trace with
  | @nil I w loc ready =>
    have live : ∀ᶠ s in arena_,s∈w.support := w.large
    filter_upwards [live] with s m
    obtain ⟨domain,valid⟩ := ready.members s m
    exact ⟨m,m,.nil domain valid⟩
  | @cons I w loc c r cs z last es ready edit run _ ih =>
    obtain ⟨raw,k,exec,rfl⟩ := run
    filter_upwards [ih,extra_eq M raw.state,
      M.calls I c.side c.pivot c.fresh ready.legal edit] with s tail current good
    obtain ⟨b,a,later⟩ := tail
    obtain ⟨_,account⟩ := current
    obtain ⟨fresh,prior,call,added⟩ := exec s b
    obtain ⟨domain,valid⟩ := ready.members s prior
    have now := fits (d:=c.side) (p:=c.pivot) domain fresh
    have post := Specialized.replace_correct domain now ready.legal valid edit call
    have paid := (good _ _ _ domain now valid call).2 k added
    refine ⟨prior,a,?_⟩
    rw [←receipt_eq (out:=raw) (loc.locate c.pivot) k b account]
    apply Replay.cons domain valid edit (Specialized.read domain valid edit.exposed).1 call post added paid
    rw [(w.uniform s prior).2.2]
    exact later

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
