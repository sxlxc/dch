module
public import DCH.Unified.Merger.DisjointCoreBack.Install
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront
namespace Hull

abbrev Edge := ℕ × ℕ
def stitch (h : Heap) (e : Edge) :=
  updField (updField h (some e.1) 9 (.ptr e.2)) (some e.2) 8 (.ptr e.1)
def sew (h : Heap) (es : List Edge) := es.foldl stitch h

structure Frame (x : Data) (h g : Heap) : Prop where
  keys : g.keys = h.keys
  read : ∀ i r, h.lookup i = some r → ∃ q, g.lookup i = some q ∧
    ∀ j : Fin 10, j.val < 8 → q j = r j
  nodes : ∀ b, ∀ i ∈ nodes x b, g.lookup i = h.lookup i

variable {x : Data} {h g f : Heap} {i k : ℕ} {es : List Edge}

theorem Frame.refl (x h) : Frame x h h :=
  ⟨rfl,fun _ _ lk => ⟨_,lk,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

theorem Frame.trans (a : Frame x h g) (b : Frame x g f) : Frame x h f := by
  refine ⟨b.keys.trans a.keys,?_,fun d j m => (b.nodes d j m).trans (a.nodes d j m)⟩
  intro j r lk
  obtain ⟨_,rd,k⟩ := a.read _ _ lk
  obtain ⟨_,l,t⟩ := b.read _ _ rd
  exact ⟨_,l,fun _ m => (t _ m).trans (k _ m)⟩

theorem high (h : Heap) (off : Away x i) (j : Fin 10) (n : 8 ≤ j.val) (w : Word) :
    Frame x h (updField h (some i) j w) := by
  refine ⟨updField_keys ..,?_,fun b k m =>
    updField_lookup_ne _ _ (fun e => off _ ((Option.some.inj e).symm ▸ m))⟩
  intro k r lk
  by_cases eq : k = i
  · subst k
    exact ⟨_,updField_lookup_self _ _ lk,fun l z => Function.update_of_ne (by omega : l ≠ j) ..⟩
  exact ⟨_,(updField_lookup_ne _ _ (by simpa using Ne.symm eq)).trans lk,fun _ _ => rfl⟩

def PointAt (x : Data) (h : Heap) (i : ℕ) := i ∈ h.keys ∧ Away x i
theorem PointAt.move (p : PointAt x h i) (a : Frame x h g) : PointAt x g i :=
  ⟨a.keys.symm ▸ p.1,p.2⟩

theorem edge_frame (p : PointAt x h i) (q : PointAt x h k) :
    Frame x h (stitch h (i,k)) :=
  (high h p.2 9 (by decide) _).trans (high _ q.2 8 (by decide) _)

inductive Path (x : Data) (h : Heap) : ℕ → ℕ → List Edge → Prop
  | stop {a} (live : PointAt x h a) : Path x h a a []
  | next {a b c es} (off : Away x a) (ne : a ≠ c)
      (step : ∃ r, h.lookup a = some r ∧ r 1 = .ptr b)
      (tail : Path x h b c es) : Path x h a c ((a,b)::es)

theorem Path.first (p : Path x h i k es) : PointAt x h i := by
  cases p with
  | stop m => exact m
  | next off _ step _ =>
    obtain ⟨_,lk,_⟩ := step
    exact ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),off⟩

theorem Path.move (p : Path x h i k es) (a : Frame x h g) : Path x g i k es := by
  induction p with
  | stop m => exact .stop (m.move a)
  | next off ne step _ ih =>
    obtain ⟨_,lk,e⟩ := step
    obtain ⟨_,rd,same⟩ := a.read _ _ lk
    exact .next off ne ⟨_,rd,(same 1 (by decide)).trans e⟩ ih

theorem Path.last (p : Path x h i k es) : PointAt x h k := by
  induction p with
  | stop m => exact m
  | next _ _ _ _ ih => exact ih

theorem Path.frame (p : Path x h i k es) : Frame x h (sew h es) := by
  suffices ∀ g, Frame x h g → Frame x g (sew g es) from this h (.refl _ _)
  induction p with
  | stop => exact fun _ _ => .refl _ _
  | next off ne step tail ih =>
    intro g fr
    have a := edge_frame ((Path.next off ne step tail).first.move fr) (tail.first.move fr)
    exact a.trans (ih _ (fr.trans a))

end Hull

end DCH.Unified.Merger.DisjointCoreBack
