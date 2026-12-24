module
public import DCH.Unified.Merger.DisjointCoreWindow.CleanNames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
open DCH.JoinDelete.Physical (Directory)

structure IndexedSpliceOutput (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u u' : Name) (cost : ℕ) (b : Bool) (p : Point) (xs : List Point) (J : Inputs)
    (G : Finset Point) (flip : Bool) (pkt : Word) (h f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (t : Store R_win 10) : Prop where
  chords : Chords x b
  splice : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t
  names : LaneNames I J G b flip p xs u u' x a lo hi t.heap
  small : (extracted t x.both).length ≤ 32
  reserve : archiveReserve (exterior t (x.archive false)) + archiveReserve (exterior t (x.archive true)) +
    archiveReserve ((extracted t x.both).map unowned) = x.reserve
  frame : ∃ core saved tab params A B es, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
    SurvivingIndices x tab a.pivot flip t core ∧ Chains core (exteriorIds t x) ∧
    core.lookup r = some (writeHeads (headerRow x) (exteriorIds t x)) ∧
    TieBookWrapper.Padded A B ∧ Certificate params B x ∧
    SavedTape saved ((mainBank t).reg 19) es ∧
    (∀ view : SpliceView, view.old = a.pivot.eval params →
      view.leftEnd = some (lo.eval params) → view.rightEnd = some (hi.eval params) →
      (∀ e ∈ savedEntries x lo a.pivot hi params B view, e ∈ (es.map cells).map projected) ∧
      (damageSites x b lo a.pivot hi (cutsNear x params B b view)).card ≤ 32 ∧
      ∀ i, Word.ptr i ∈ sitePorts.map (windowBank t).reg ↔
        i ∈ damageSites x b lo a.pivot hi (cutsNear x params B b view)) ∧
    t.size + (damageOwners x lo a.pivot hi).card + (if flip then 0 else 4) =
      h.keys.card + f.keys.card + es.length + (if flip then 0 else 4*xs.length)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem CleanSplice.input_chords
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t)
    (fixed : ChordInput r h b) : Chords x b := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨before,tab,old,live,lane,cuts⟩ := st.stage.origin
  simpa only [Chords,← lane,← cuts] using fixed before old tab live

theorem CleanSplice.output
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G flip) (chords : Chords x b) :
    ∃ u', IndexedSpliceOutput D r I K u u' cost b p xs J G flip pkt h f x a lo hi t := by
  obtain ⟨u',names⟩ := out.names edit
  obtain ⟨v,s,y,w,saved,tab,st,made,joined,head,_⟩ := out.state
  obtain ⟨old,g,base,k,z,q,keys,live,log,idx,det,save,params,A,B,pad,cert,snap⟩ := st.history
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨core,part,keep⟩ := joined.outside ready.near
  have mp : a.pivot ∈ x.all := inAll (anchor_lane ready.near (by simp))
  have sel (i) := (out.selection i).trans (st.stage.selection i).symm
  obtain ⟨chains,root⟩ := surviving_archives (flip:=flip) live log idx det mp
    (fun i => (sel i).trans (keep_selected save i).symm) keep
  rw [← head] at snap
  obtain ⟨es,tape,covers⟩ := snap.covers live.graph pad cert ready.near
  refine ⟨u',chords,out,names,extracted_length live.graph t,reserve_split ..,core,saved,tab,params,A,B,es,
    part,st.apart,surviving_indices live log idx det mp sel keep,chains,root,pad,cert,tape,?_,?_⟩
  · intro view center l r
    exact ⟨covers view center l r,affected_card live ready.logic (cert.directions b)
      (anchor_lane ready.near) view,affected_cover live.graph pad cert chords ready.near out.selection l center r⟩
  let os := damageOwners x lo a.pivot hi
  have domain : os.image OwnerRec.addr ⊆ g.keys := by
    intro i m
    obtain ⟨o,hit,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp (owners_mem hit)
    exact Finmap.mem_keys.mpr (live.placed.old (Finmap.mem_of_lookup_eq_some
      (owner_access live.graph mz own).2.1))
  have inj : (os.image OwnerRec.addr).card = os.card := Finset.card_image_of_injOn
    (fun _ m _ n => owner_injective live.graph ready.logic (owners_mem m) (owners_mem n))
  have retired : w.keys.card + os.card = h.keys.card := by
    rw [det.keys,idx.keys,log.keys,← inj,← keys];exact Finset.card_sdiff_add_card_eq_card domain
  have size : s.size = w.keys.card + (es.length + f.keys.card) := by
    rw [Store.size,st.heap.size,rows_union_card st.apart,tape.keys,List.toFinset_card_of_nodup tape.unique,
      List.length_map]
  have eq : t.size = y.size := congrArg Finset.card joined.size
  change t.size + os.card + _ = _
  cases flip
  · have res : Replaced D xs a (scrubIncident v (tab a.pivot)) w (saved ∪ f)
        (mainBank s) (mainBank y) := made.result
    have sz : y.size + 4 = s.size + 4 * xs.length := res.size
    simp only [Bool.false_eq_true,ite_false];omega
  obtain ⟨_,_,_,_,same⟩ := made.result
  have sz : y.size = s.size := congrArg Finset.card same
  simp only [ite_true];omega

theorem indexedSplice_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi, (cleanSpliceRoutine flip).Runs s t (56987 + 96*xs.length)
      (C_core * volume I + f.keys.card + 12 + 4*xs.length) ∧
      IndexedSpliceOutput D r I K u u' cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨t,x,a,lo,hi,run,out⟩ := cleanSpliceRoutine_runs rep edit part cur root input
  have chords := out.input_chords fixed
  obtain ⟨u',post⟩ := out.output edit chords
  exact ⟨t,u',x,a,lo,hi,run,post⟩

end DCH.Unified.Merger.DisjointCoreWindow
