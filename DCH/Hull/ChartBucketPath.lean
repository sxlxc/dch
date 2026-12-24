module

public import DCH.Hull.ChartBucketPublication
public import DCH.Parametric.HierarchySeekMachine
import Mathlib.Tactic

/-! A chunk location descends one historical directory. Each fork tests
both endpoint keys against its separator. A terminal continues at the
selected child's sidecar, and a straddled fork stops in its own page. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Locate
open PointerMachine HeapFrame IntervalTree
open Sentinels.Symbolic (Side)
open Sentinels.Symbolic.RecordKeys
open PageCollectMachine (items)
open HierarchySeekMachine (Handles)
open BucketMemory.Native.Historical (SideAt)
open scoped Classical

abbrev Six := Fin 6→Word

def branch (l r : ℕ) : Side → Word
  | .left => .ptr l
  | .right => .ptr r
  | .middle => .nil

inductive Begin (h : Rows 6) : Word → Word → Prop
  | stop : Begin h .nil .nil
  | root {a i row} (read : h.lookup a=some row) (link : row 0=.ptr i) :
      Begin h (.ptr a) (.ptr i)

inductive Path (h : Rows 6) (fb : Row) (tag : Point→ℕ) (lo hi : Key) :
    Word → Word → Word → ℕ → Prop
  | stop {v} : Path h fb tag lo hi v .nil v 0
  | leaf {v i row child slot key start out n} (read : h.lookup i=some row)
      (end_ : row 0=.nil) (page : row 2=.ptr child) (ptr : row 3=.ptr slot)
      (key_ : h.lookup slot=some key) (more : Begin h (key 3) start)
      (tail : Path h fb tag lo hi (.ptr child) start out n) :
      Path h fb tag lo hi v (.ptr i) out (n+1)
  | fork {v i row x l r a b out n} (read : h.lookup i=some row)
      (mid : row 0=.ptr x) (left : row 2=.ptr l) (right : row 3=.ptr r)
      (cut : SideAt fb tag h x (.separator a b))
      (tail : Path h fb tag lo hi v (branch l r (side lo hi a b).ret.1) out n) :
      Path h fb tag lo hi v (.ptr i) out (n+1)
  | mono {v i out n k} (path : Path h fb tag lo hi v i out n) (le : n≤k) :
      Path h fb tag lo hi v i out k

theorem unproject {h : Rows 6} {a row} (read : (Arena.project h).lookup a=some row) :
    ∃w,h.lookup a=some w ∧ Arena.dataFields (F:=4) w=row := by
  rw [Arena.project_lookup] at read
  exact Option.map_eq_some_iff.mp read

def Next (h : Rows 6) (fb : Row) (tag : Point→ℕ) (lo hi : Key)
    (slot page : ℕ) (output : Word × ℕ) :=
  ∃key start,h.lookup slot=some key ∧ Begin h (key 3) start ∧
    Path h fb tag lo hi (.ptr page) start output.1 output.2

theorem shared_path {α : Type} {h : Rows 6} {fb tag} {addr slot : α→ℕ}
    {p : Page α} {i d cut} (lo hi : Key)
    (st : PageSeekMachine.Stored addr slot fb tag (Arena.project h) p i d cut)
    (v : Word) (tail : Option (Item α) → Word × ℕ) (here : tail none=(v,0))
    (further : ∀e∈items p,Next h fb tag lo hi (slot e.data) (addr e.data) (tail (some e))) :
    let chosen := (Page.shared lo hi p).ret
    Path h fb tag lo hi v (.ptr i) (tail chosen.1).1 (chosen.2+(tail chosen.1).2) := by
  induction st with
  | @tip e i d rd _ _ _ =>
    obtain ⟨row,read,shape⟩ := unproject rd
    obtain ⟨key,start,key_,more,rest⟩ := further e List.mem_cons_self
    have step := Path.leaf (v:=v) read (congrFun shape 0) (congrFun shape 2) (congrFun shape 3) key_ more rest
    exact step.mono (by simp [Page.shared,Nat.add_comm])
  | @fork _ _ a b l r i d x j k ld rd lt rt sep valid read _ _ _ il ir =>
    obtain ⟨row,rd_,shape⟩ := unproject read
    have lc := il (fun e he => further e (List.mem_append_left _ he))
    have rc := ir (fun e he => further e (List.mem_append_right _ he))
    have step {out n} (path : Path h fb tag lo hi v (branch j k (side lo hi a b).ret.1) out n) :
        Path h fb tag lo hi v (.ptr i) out (n+1) :=
      .fork rd_ (congrFun shape 0) (congrFun shape 2) (congrFun shape 3) ⟨sep,valid⟩ path
    have unit : 1≤(side lo hi a b).ret.2 := by simp only [side];split <;> simp
    simp only [Page.shared]
    cases dir : (side lo hi a b).ret.1 with
    | left =>
      have path := step (by rw [dir];exact lc)
      exact path.mono (by dsimp only; omega)
    | right =>
      have path := step (by rw [dir];exact rc)
      exact path.mono (by dsimp only; omega)
    | middle =>
      have path := step (out:=v) (n:=0) (by rw [dir];exact .stop)
      simp only [here]
      exact path.mono (by omega)

def addr (c : Config) : Handles := fun k t => c.page (self k t).addr

theorem locate_path {c : Config} {h : Rows 6} {fb : Row} {slot : Handles} {k t w}
    (lo hi : Key) (st : HierarchySeekMachine.Stored (addr c) slot fb c.tag (Arena.project h) k t w) :
    let z := (locate lo hi k t).ret
    ∃start,Begin h w start ∧ Path h fb c.tag lo hi (.ptr (addr c k t)) start (.ptr (c.page z.1.addr)) z.2 := by
  induction k generalizing w with
  | zero =>
    cases st with
    | leaf _ _ _ => exact ⟨.nil,.stop,Path.stop.mono (Nat.zero_le _)⟩
  | succ k ih =>
    cases st with
    | @node _ _ m i d cut lower upper point header page next below =>
      obtain ⟨row,read,shape⟩ := unproject header
      let parent := Word.ptr (addr c (k+1) t)
      let tail : Option (Item (Tree k)) → Word × ℕ
        | none => (parent,0)
        | some e =>
          let z := (locate lo hi k e.data).ret
          (.ptr (c.page z.1.addr),z.2)
      have go := shared_path lo hi page parent tail rfl (by
        intro e he
        have child := below e he
        obtain ⟨start,more,path⟩ := ih child
        obtain ⟨data,hit,port⟩ := child.head
        obtain ⟨key,rd,slots⟩ := unproject hit
        have eq : key 3=next e := (congrFun slots 3).trans port
        exact ⟨key,start,rd,eq.symm ▸ more,path⟩)
      refine ⟨_,.root read (congrFun shape 0),?_⟩
      simp only [locate] at *
      cases eq : (Page.shared lo hi t.2.dir).ret.1 <;> rw [eq] at go <;> exact go.mono (Nat.le_succ _)

end DCH.Primal.Physical.ChartIndex.Buckets.Locate
