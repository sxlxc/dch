module

public import DCH.Hull.ChartBucketDescent
import Mathlib.Tactic

/-! The location query starts with the chart's ordinary root page and
its update sidecar. It returns the selected page's registry descriptor,
or null on the empty tree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Locate
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open Merger.Physical.BridgeCode (Script Atom assign)
open scoped Classical
local notation "p" => NavigationRoute.port

def back : Code := .seq (assign (.clear (p 4))) (.branch (.equal (p 0) (p 4)) .skip
  (.atom (.read (p 0) 4 (p 0))))
def search : Program := .seq (p 4) program (back.code (p 4))

def Stored (c : Config) (h : Rows 6) (fb : Row) (w : Word) : Root → Prop
  | .empty => w=.nil
  | .live k t => ∃slot,HierarchySeekMachine.Stored (addr c) slot fb c.tag (Arena.project h) k t w

structure Index (c : Config) (h : Rows 6) (epoch : Epoch) (fb : Row) (w : Word) : Prop where
  hierarchy : Stored c h fb w (Root.named c.tag epoch.tree.root)
  links : ∀j∈epoch.tree.root.nodes,∃row,h.lookup (c.page j)=some row ∧ row 4=.ptr (c.registry.nodes.address (.head j))

abbrev location (c : Config) (epoch : Epoch) (x y : Leaf) :=
  (Sentinels.Symbolic.location (powers c.tag) epoch x y).ret

def destination (c : Config) (epoch : Epoch) (x y : Leaf) := (location c epoch x y).data
def clock (N : ℕ) (c : Config) (epoch : Epoch) (x y : Leaf) :=
  (2*N+27)*(location c epoch x y).clock+17

private theorem selected {α : Type} (exp : Point→ℕ) (lo hi : Leaf) (page : Sentinels.Symbolic.Page α)
    {e} (chosen : (page.shared exp lo hi).ret.1=some e) : e∈page.items := by
  induction page with
  | tip => simp [Sentinels.Symbolic.Page.shared] at chosen;simpa [Sentinels.Symbolic.Page.items] using chosen.symm
  | fork _ _ a b l r il ir =>
    simp only [Sentinels.Symbolic.Page.shared] at chosen
    cases eq : (Sentinels.Symbolic.side exp lo hi a b).ret.1 <;> rw [eq] at chosen
    · exact List.mem_append_left _ (il chosen)
    · exact List.mem_append_right _ (ir chosen)
    · contradiction

private theorem node (exp : Point→ℕ) (lo hi : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree k) :
    (Sentinels.Symbolic.locate exp lo hi k t).ret.1.addr∈Sentinels.Symbolic.nodes k t := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih =>
    simp only [Sentinels.Symbolic.locate,Sentinels.Symbolic.nodes]
    cases eq : (t.2.dir.shared exp lo hi).ret.1 with
    | none => exact List.mem_cons_self
    | some e => exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,selected exp lo hi _ eq,ih _⟩)

theorem destination_mem {c : Config} {epoch : Epoch} {x y : Leaf} {u}
    (found : destination c epoch x y=some u) : u∈epoch.tree.root.nodes := by
  unfold destination location at found
  cases eq : epoch.tree.root with
  | empty => simp [Sentinels.Symbolic.location,eq] at found
  | live k t =>
    simp only [Sentinels.Symbolic.location,eq,Option.some.injEq] at found
    subst u
    exact node _ _ _ _ _

def pageWord (c : Config) (d : Option ℕ) := (d.map fun u => Word.ptr (c.page u)).getD .nil

private theorem descent {c : Config} {h m epoch fb w} (ok : At c h m epoch) (nav : Index c h epoch fb w)
    (x y : Leaf) :
    ∃start,Begin h w start ∧ Path h fb c.tag (Key.named c.tag x) (Key.named c.tag y)
      c.root start (pageWord c (destination c epoch x y)) (location c epoch x y).clock := by
  obtain ⟨_,dir,_,_⟩ := ok.routing.rows
  have st := nav.hierarchy
  unfold destination location
  cases rt : epoch.tree.root with
  | empty =>
    simp only [rt,Root.named,Directory,Stored] at dir st
    simp only [Sentinels.Symbolic.location,rt]
    rw [dir,st]
    exact ⟨.nil,.stop,Path.stop.mono (Nat.zero_le _)⟩
  | live k t =>
    simp only [rt,Root.named,Directory,Stored] at dir st
    obtain ⟨slot,rep⟩ := st
    obtain ⟨start,initial,run⟩ := locate_path (Key.named c.tag x) (Key.named c.tag y) rep
    rw [locate_named] at run
    have id_ : c.root=.ptr (addr c k (treeNamed c.tag k t)) := by rw [dir.1];cases k <;> rfl
    simp only [Sentinels.Symbolic.location,rt,id_]
    exact ⟨start,initial,run.mono (Nat.le_succ _)⟩

private theorem back_exec {s : Full} {c : Config} {epoch fb w} (nav : Index c s.heap epoch fb w)
    (x y : Leaf) (ptr : s.reg (p 0)=pageWord c (destination c epoch x y)) :
    ∃t,back.exec s=some t ∧ t.heap=s.heap ∧ t.reg (p 0)=Registry.Native.page c.registry (destination c epoch x y) := by
  cases eq : destination c epoch x y with
  | none =>
    rw [eq] at ptr
    refine ⟨s.put (p 4) .nil,?_,rfl,?_⟩
    · simp [back,Script.exec,Atom.exec,assign,Assignment.eval,Comparison.target,Store.put,ptr,pageWord]
    · simp [Store.put,ptr,pageWord,Registry.Native.page,Incidence.Native.ownerWord]
  | some j =>
    rw [eq] at ptr
    obtain ⟨row,rd,link⟩ := nav.links j (destination_mem eq)
    refine ⟨(s.put (p 4) .nil).put (p 0) (.ptr (c.registry.nodes.address (.head j))),?_,rfl,?_⟩
    · simp [back,Script.exec,Atom.exec,assign,Assignment.eval,Comparison.target,Store.put,ptr,pageWord,rd,link]
    · simp [Store.put,Registry.Native.page,Incidence.Native.ownerWord]

theorem search_runs {N : ℕ} (limit : NavigationCompare.clock≤N)
    {c : Config} {m epoch q fb} (s : Full) (a : Archive c s.heap m epoch q fb)
    (nav : Index c s.heap epoch fb (s.reg (p 3))) (page : s.reg (p 0)=c.root)
    (x y : Leaf) (keys : PairAt q fb c.tag (s.reg (p 1)) (s.reg (p 2)) (Key.named c.tag x) (Key.named c.tag y)) :
    ∃t,search.Runs s t (clock N c epoch x y) s.size ∧ t.heap=s.heap ∧
      t.reg (p 0)=Registry.Native.page c.registry (destination c epoch x y) ∧
      Registry.Native.Room c.registry (destination c epoch x y) := by
  obtain ⟨start,begin_,path⟩ := descent a.index nav x y
  obtain ⟨l,r,lo,hi,a1,a2⟩ := keys
  obtain ⟨u,run,heap,target⟩ := program_runs s limit a.fallback (a1.mono a.reads) (a2.mono a.reads)
    begin_ path lo hi page rfl
  obtain ⟨t,go,last,out⟩ := back_exec (s:=u) (heap ▸ nav) x y target
  have calls := Routine.seq_runs (p 4) run (back.sound (p 4) go).1
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨_,calls.mono le_rfl (by omega),last.trans heap,out,
    fun j found => a.index.routing.active _ (destination_mem found)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Locate
