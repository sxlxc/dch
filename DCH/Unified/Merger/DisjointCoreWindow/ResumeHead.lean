module
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

open CutList SideQueue
variable {I J : Inputs} {K G : Finset Point} {b d flip : Bool} {p : Point} {xs : List Point}
  {z : SiteData} {zs tail : List SiteData} {s t v : Store R_win 10}
  {f : Heap} {x data : Data} {w : Interval} {u u' : Name} {r : ℕ}
  {a : Anchors} {lo hi : Loc}

theorem edit_graph (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t) :
    ∃ old, Graph x r old := by
  cases flip
  · exact (show ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ from out).clipped.graph
  obtain ⟨_,dem⟩ : u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs v t := out
  obtain ⟨_,graph,_⟩ := dem.original
  exact ⟨_,graph⟩

theorem prepare_nonempty (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    (first : side zs d = z :: tail) (ne : z.inner ≠ [])
    (hp : s.heap = t.heap) (cur : s.reg (win (head d)) = t.reg (win (head d)))
    (opp : w.lane = data.lane (!d)) (west : s.reg (win 17) = .ptr w.lo.node)
    (east : s.reg (win 18) = .ptr w.hi.node) :
    ∃ y h rest, (prepareHead d).Runs s y 27 s.size ∧ y.heap = s.heap ∧
      ResumeInput (windowBank y) z h rest (front (tail.map SiteData.addr)) (data.lane (!d)) ∧
      ∃ j, Suspended z j := by
  obtain ⟨old,graph⟩ := edit_graph out
  obtain ⟨_,g,_,_,sp,_,_,route,_,_,sites,_⟩ := out.routed.result
  have cl := sites d z (by simp [first])
  have rd : guards (windowBank s) w := by
    refine ⟨?_,west,east⟩
    change ∃ j, TaggedLane.Tagged s.heap _ j
    rw [hp,opp];exact (out.routed.paths _).2.1
  obtain ⟨y,go,heap,reg,_,_,_,slice⟩ := prepareHead_runs rd d
  rw [opp] at slice
  rw [cur,route.heads,first] at reg
  rw [← hp,← heap] at sp
  obtain ⟨h,input⟩ := resume_input (s:=windowBank y) graph route sp first cl reg slice
  exact ⟨y,h,_,go,heap,input,suspended_of_closed cl ne⟩

def reopenHead (d : Bool) : Routine R_win 10 :=
  .seq (win 8) (prepareHead d) ((reopenSingle d).bank spare)

theorem reopenHead_runs (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    (first : side zs d = z :: tail) (ne : z.inner ≠ []) (single : Suspended z false)
    (hp : s.heap = t.heap) (cur : s.reg (win (head d)) = t.reg (win (head d)))
    (opp : w.lane = data.lane (!d)) (west : s.reg (win 17) = .ptr w.lo.node)
    (east : s.reg (win 18) = .ptr w.hi.node) :
    ∃ y, (reopenHead d).Runs s y 91 s.size ∧ y.size+1 = s.size ∧
      y.reg (win 4) = front (tail.map SiteData.addr) ∧
      ∃ h rest, Reopened (windowBank s) (windowBank y) z h rest
        (front (tail.map SiteData.addr)) (data.lane (!d)) d := by
  obtain ⟨k,h,rest,go,heap,input,_⟩ := prepare_nonempty out first ne hp cur opp west east
  obtain ⟨y,run,res⟩ := reopenSingle_runs input single d
  let ext := k.extra (R:=124) (K:=spare)
  have call := (reopenSingle d).bank_runs ext run
  rw [show (windowBank k).extend ext = k from Store.extend_base _] at call
  obtain ⟨i,eq,off,ks⟩ := res.released
  change y.heap.keys = k.heap.keys.erase i at ks
  rw [heap] at ks
  have hit : i ∈ s.heap.keys := by
    rw [← heap]
    obtain ⟨_,_,⟨j,addr,_,storage⟩,_⟩ := single.choose_spec
    obtain rfl := Word.ptr.inj (eq.symm.trans addr)
    change i ∈ (windowBank k).heap.keys
    rw [input.split.eq,storage,Finmap.mem_keys,Finmap.mem_union]
    exact .inl (Finmap.mem_insert.mpr (.inl rfl))
  refine ⟨_,(Routine.seq_runs (win 8) go call).mono le_rfl (max_le le_rfl go.output_size),
    ?_,?_,h,rest,?_⟩
  · change y.heap.keys.card+1 = s.heap.keys.card
    rw [ks,Finset.card_erase_add_one hit]
  · simpa [Store.extend,win] using res.next
  rw [show windowBank (y.extend ext) = y from Store.base_extend _ _]
  exact ⟨⟨i,eq,off,ks⟩,res.next,res.result⟩

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
