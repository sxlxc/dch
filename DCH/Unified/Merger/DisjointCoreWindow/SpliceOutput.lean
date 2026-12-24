module
public import DCH.Unified.Merger.DisjointCoreWindow.NameMap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

/-- Postcondition at the link step, before clipping or opening any site. -/
structure SpliceOutput (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u u' : Name) (cost : ℕ) (b : Bool) (p : Point) (xs : List Point) (J : Inputs)
    (G : Finset Point) (flip : Bool) (pkt : Word) (h f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (t : Store R_win 10) : Prop where
  state : ∃ w, w.keys = h.keys ∧
    SplicedWindow D r I K u cost b p xs J G flip pkt w f x a lo hi t
  names : LaneNames I J G b flip p xs u u' x a lo hi t.heap
  hull : (mainBank t).reg 20 = a.preHull ∧ (mainBank t).reg 21 = a.postHull
  selectedSites : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  small : (extracted t x.both).length ≤ 32
  reserve : archiveReserve (exterior t (x.archive false)) + archiveReserve (exterior t (x.archive true)) +
    archiveReserve ((extracted t x.both).map unowned) = x.reserve
  frame : ∃ core saved params A B es, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
    Chains core (exteriorIds t x) ∧
    core.lookup r = some (writeHeads (headerRow x) (exteriorIds t x)) ∧
    TieBookWrapper.Padded A B ∧ Certificate params B x ∧
    SavedTape saved ((mainBank t).reg 19) es ∧
    (∀ view : SpliceView, view.old = a.pivot.eval params →
      view.leftEnd = some (lo.eval params) → view.rightEnd = some (hi.eval params) →
      ∀ e ∈ savedEntries x lo a.pivot hi params B view, e ∈ (es.map cells).map projected) ∧
    t.size + (damageOwners x lo a.pivot hi).card + (if flip then 0 else 4) =
      h.keys.card + f.keys.card + es.length + (if flip then 0 else 4*xs.length)

theorem saved_length {g k z : Heap} {head : Word} {es vs : List GuardWindow.Saved.EdgeRow}
    (one : Split z h f) (two : Split z g k)
    (left : GuardWindow.Saved.Listing h head es) (right : GuardWindow.Saved.Listing g head vs) :
    es.length = vs.length := by
  induction es generalizing vs head with
  | nil =>
    cases vs with
    | nil => rfl
    | cons => simp [GuardWindow.Saved.Listing] at left right; simp [left] at right
  | cons e es ih =>
    obtain ⟨rfl,r,_,lk,_,_,_,_,tail⟩ := left
    cases vs with
    | nil => simp [GuardWindow.Saved.Listing] at right
    | cons v vs =>
      obtain ⟨eq,q,_,rd,_,_,_,_,more⟩ := right
      rw [← Word.ptr.inj eq] at rd
      obtain rfl := Option.some.inj ((one.read lk).symm.trans (two.read rd))
      exact congrArg Nat.succ (ih tail more)

theorem SplicedWindow.output {w : Heap}
    (out : SplicedWindow D r I K u cost b p xs J G flip pkt w f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G flip) (keys : w.keys = h.keys) :
    ∃ u', SpliceOutput D r I K u u' cost b p xs J G flip pkt h f x a lo hi t := by
  obtain ⟨u',names⟩ := out.names edit
  obtain ⟨es₀,saved₀,tape₀,⟨rest,split₀⟩,size,small,res⟩ := out.accounting
  obtain ⟨core,saved,params,A,B,sp,apart,paths,root,pad,cert,es,tape,covers⟩ := out.finalFrame
  refine ⟨u',⟨w,keys,out⟩,names,out.hull,out.selection,small,res,
    core,saved,params,A,B,es,sp,apart,paths,root,pad,cert,tape,covers,?_⟩
  have eq : es₀.length = es.length := by
    exact saved_length split₀ (sp.swap apart).1 tape₀.rows tape.rows
  rwa [keys,eq] at size

theorem boundedSplice_runs {s : Store R_win 10}
    (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G flip)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi, (prepareClearSpliceRoutine flip).Runs s t (C_splice*(1+xs.length))
      (C_core * volume I + C_splice*(1+xs.length) + f.keys.card) ∧
      SpliceOutput D r I K u u' cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨t,w,x,a,lo,hi,run,keys,out⟩ := prepareClearSpliceRoutine_runs rep edit part cur root input
  obtain ⟨u',post⟩ := out.output edit keys
  obtain ⟨work,space⟩ := splice_budget xs.length
  exact ⟨t,u',x,a,lo,hi,run.mono work (by omega),post⟩

end DCH.Unified.Merger.DisjointCoreWindow
