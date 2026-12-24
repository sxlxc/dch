module

public import DCH.Hull.ChartSlotPackedExecute
import Mathlib.Tactic

/-! Install the counted singleton in the native heap. The register map
leaves the rank header, free and release stacks and level unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open RecordFields (Growing script_effect)

def leafPort : Fin 16 ↪ Fin 24 := by
  let f : Fin 16 → Fin 24 := ![0,1,22,3,4,2,6,7,8,9,11,15,16,17,18,19]
  exact ⟨f,by
    have hit : ∀i k,f i=f k → i=k := by unfold f;decide
    exact fun {i k} => hit i k⟩

def makeLeaf : Code 24 := RegisterMap.program JoinDelete.Physical.Singleton.program leafPort

theorem growing_make_leaf : Growing makeLeaf := by
  have good : Growing JoinDelete.Physical.Singleton.newRows := straight _ (by decide)
  have full : Growing JoinDelete.Physical.Singleton.program :=
    (good.bank 6).seq (script_effect true _ _) 0
  exact full.map _

def RankPorts (i : Fin 24) : Prop := i ∈ [5,10,12,13,14]

theorem make_leaf_runs (s : Raw 24) (p : Point)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) :
    ∃t r b o,makeLeaf.Runs s t 31 (s.size+3) ∧ JoinDelete.Physical.Singleton.Ready t.heap r b o p ∧ Extends s.heap t.heap ∧ b∉s.heap ∧
      t.reg 22=.ptr r ∧ t.reg 3=.ptr b ∧ t.reg 4=.ptr o ∧
      ∀i,RankPorts i → t.reg i=s.reg i := by
  obtain ⟨u,r,b,o,go,data_,old,_,fresh,root,base,slot⟩ :=
    JoinDelete.Physical.Singleton.program_runs (RegisterMap.gather leafPort s) p x y
  have run := RegisterMap.runs _ leafPort s.reg go
  rw [RegisterMap.store_gather] at run
  refine ⟨_,r,b,o,run,data_,old,fresh b (by simp),?_,?_,?_,?_⟩
  · exact (RegisterMap.inside leafPort s.reg u.reg 2).trans root
  · exact (RegisterMap.inside leafPort s.reg u.reg 3).trans base
  · exact (RegisterMap.inside leafPort s.reg u.reg 4).trans slot
  · intro i mem
    exact RegisterMap.outside _ _ _ ((show ∀i : Fin 24,i∈[5,10,12,13,14] → ∀k,leafPort k≠i by
      decide) i mem)

theorem moved_leaf {r b o : ℕ} {K : Rows 9} {g : Names} {p : Point}
    (e : Embeds g ∅ H K) (data_ : JoinDelete.Physical.Singleton.Ready H r b o p) :
    JoinDelete.Physical.Singleton.Ready K (g r) (g b) (g o) p := by
  refine ⟨data_.distinct.map g.injective,?_,?_,?_⟩
  · rw [e.localRow _ _ data_.header]
    congr 1;funext i;fin_cases i <;> rfl
  · rw [e.localRow _ _ data_.point]
    congr 1;funext i;fin_cases i <;> rfl
  · rw [e.localRow _ _ data_.occurrence]
    congr 1;funext i;fin_cases i <;> rfl

theorem packed_leaf (s : Host 24) (p : Point) (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (start : Start s w frame H mate) :
    ∃t k K next r b o,(compile makeLeaf).Runs s t 217 (s.size+6) ∧
      Start t k frame K next ∧ Kept H w mate K k next ∧ Extends H K ∧ b∉H ∧ JoinDelete.Physical.Singleton.Ready K r b o p ∧
      t.reg 22=.ptr r ∧ t.reg 3=.ptr b ∧ t.reg 4=.ptr o ∧
      ∀i,RankPorts i → t.reg (reg i)=s.reg (reg i) := by
  obtain ⟨u,r,b,o,call,data_,old,fresh,root,base,slot,same⟩ := make_leaf_runs (window s H) p x y
  rw [← defer_eq growing_make_leaf] at call
  obtain ⟨t,k,g,K,next,run,finish,ext,rec_⟩ := dispatch start call old
  have free : g b∉H := fun hit =>
    fresh (g.injective (rec_.held _ hit) ▸ hit)
  refine ⟨t,k,K,next,g r,g b,g o,run,finish,rec_.retains,ext,free,moved_leaf rec_.image data_,?_,?_,?_,?_⟩
  · exact (rec_.heap.ports 22).trans (congrArg (word g) root)
  · exact (rec_.heap.ports 3).trans (congrArg (word g) base)
  · exact (rec_.heap.ports 4).trans (congrArg (word g) slot)
  · intro i mem
    rw [rec_.heap.ports i,row_apply,same i mem]
    exact live_fixed (start.ready.2 i) rec_.held

theorem leaf_state (v : Tagged hs hp j) (p : Point) (fresh_ : p∉v.data.live)
    (s t : Host 24) (K : Rows 9) (r b o : ℕ)
    (state : Blocks.State v db ids (slotBank (window s H) m) m)
    (roots : ∀u∈v.data.frame.epoch.head.ranks.flatten,
      Group.Native.Live d H (content m db u) (v.data.frame.epoch.head.blocks.get u))
    (ext : Extends H K) (data_ : JoinDelete.Physical.Singleton.Ready K r b o p) (root : t.reg 22=.ptr r)
    (same : ∀i,RankPorts i → t.reg (reg i)=s.reg (reg i)) :
    let d' := withLeaf d p r b o
    Blocks.State v db ids (slotBank (window t K) m) m ∧
      PointsTo d' K (t.reg 22) ((BlockState.primary hs).singleton p).ret ∧
      ∀u∈v.data.frame.epoch.head.ranks.flatten,
        Group.Native.Live d' K (content m db u) (v.data.frame.epoch.head.blocks.get u) := by
  refine ⟨⟨⟨?_,?_,?_,state.ready.rank,state.ready.separated,?_⟩,state.space⟩,?_,?_⟩
  · exact (same 10 (by unfold RankPorts;decide)).trans state.ready.root
  · change Header.Level (t.reg (reg 5)) j
    rw [same _ (by unfold RankPorts;decide)];exact state.ready.level
  · change Pool db m (t.reg (reg 12)) (t.reg (reg 13)) _
    rw [same _ (by unfold RankPorts;decide),same _ (by unfold RankPorts;decide)]
    exact state.ready.pool
  · change Release m (t.reg (reg 14))
    rw [same _ (by unfold RankPorts;decide)];exact state.ready.release
  · rw [root];exact ⟨present_leaf hs p,⟨Root.grown hs d data_⟩⟩
  · intro u mem
    obtain ⟨alive,⟨q⟩⟩ := roots u mem
    refine ⟨alive,⟨q.move ext ?_⟩⟩
    intro z hz
    apply Function.update_of_ne
    intro eq
    apply fresh_
    apply (mem_blockUnion ..).mpr
    refine ⟨v.data.frame.epoch.head.blocks.get u,?_,eq ▸ hz⟩
    obtain ⟨row_,hr,hu⟩ := List.mem_flatten.mp mem
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hr,List.mem_map_of_mem hu⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
