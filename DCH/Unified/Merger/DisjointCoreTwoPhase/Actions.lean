module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeBranch
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Terminal
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Aligned
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Reopen
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkHit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch PerturbCmp GuardWindowBridge Schedule
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)
open DCH.Unified.JoinDelete (rCopy)

def finishTerminal : Machine :=
  .seq (port 27) (.seq (port 27) terminalRoutine (.seq (port 27)
    (rCopy (port 3) (slot (Emit.source 3))) (rCopy (slot (arg 8)) (port 0)))) saveHeader

def branch : Action → Machine
  | .ray back => .seq (port 27) requeue (rayRoutine back)
  | .probe closed => probeBranch closed
  | .walk back => Walk.dispatch back
  | .reopen => reopenProbe
  | .terminal => finishTerminal

def stepSiteRoutine : Machine :=
  .seq (port 27) popAndClassifyRoutine (route branch tags)

inductive LocalInput (s u : State) (z : SiteData) (p q l r w : Word) : Action → Prop
  | ray {back d a b stop vs S T G τ} {c : PointCertificate S T G}
      (input : RayInput s.heap z back d a b p q l r w stop vs)
      (geom : Scan.Geometry τ z back d a b c) : LocalInput s u z p q l r w (.ray back)
  | probe {c f n} (data : ProbeInput u z p q l r w c f n) :
      LocalInput s u z p q l r w (.probe z.closed)
  | walk {back n} {f : Heap} {x : ℝ × Word} {pre xs : SplitterIO.Entries} {ks : List ℝ} {vs : List Loc}
      (head : f.lookup z.addr = some (siteRow z p q l r))
      (cursor : saved u anchor = .ptr z.addr) (target : Walk.target u z back = x.2)
      (tail : saved u (arg 8) = w) (live : x.2 ≠ .nil) (first : ∀ y ∈ pre, y.2 ≠ x.2)
      (rep : Rep z.handle p q z.entries n z.storage) (part : Split u.heap z.storage f)
      (phi : z.splitterPhi = fastSplitter.openPhi z.entries n)
      (cut : z.entries = traversal back (pre ++ x::xs)) (len : z.keys.length = z.inner.length)
      (rest : ks.zip (vs.map fun v => Word.ptr v.cache) = traversal back xs)
      (size : ks.length = vs.length)
      {c phy pool es events τ S T G} {e : EdgeEquality S T G}
      {neighbor : Loc} (rows : Crossing.Discovery (Walk.aimed u z back) f z back c neighbor)
      (issue : Crossing.NewIssue (Walk.aimed u z back) f z back c neighbor phy pool es events)
      (geom : Crossing.Geometry c back τ e) : LocalInput s u z p q l r w (.walk back)
  | reversed {back n f} (miss : Walk.target u z back = .nil)
      (data : Walk.NoContact u z back p q l r w n f) : LocalInput s u z p q l r w (.walk back)
  | reopen {c f n} (data : ReopenInput u z p q l r w c f n) :
      LocalInput s u z p q l r w .reopen
  | terminal {phy pool es xs query} (data : TerminalInput u z phy pool es xs query)
      (tail : saved u (arg 8) = w)
      (nil : z.handle = .nil) (empty : z.entries = []) (items : z.inner = []) :
      LocalInput s u z p q l r w .terminal

inductive LocalOutput (s u t : State) (z : SiteData) (l r w : Word) :
    Action → List SiteData → ℕ → Prop
  | ray {back y stop d a b rt S T G τ} {c : PointCertificate S T G}
      (head : (low t).reg 0 = .ptr z.addr) (tail : field t.heap z.addr 9 = w)
      (result : y = Scan.finished z back d a b rt)
      (was : (boundary z back).kind = .awaiting)
      (bound : t.heap.lookup (boundary y back).addr = some (boundRow (boundary y back) stop))
      (line : t.heap.lookup d.addr = some (lineRow (Scan.record d a b rt)))
      (matches_ : (boundary y back).matches τ back (.selected c))
      (decrease : sliceLen t.heap (back,y) - 1 < sliceLen s.heap (back,z))
      (keep : saved t = saved u) :
      LocalOutput s u t z l r w (.ray back) [y]
        (sliceLen s.heap (back,z) - (sliceLen t.heap (back,y) - 1))
  | probe {v : State} {c f n k} {sites : List SiteData}
      (heap : t.heap = v.heap) (answer : Answer u v z c f l r n k sites)
      (shape : (sites.length = 1 ∧ (low t).reg 0 = w) ∨
       ∃ x y, sites = [x,y] ∧ (low t).reg 0 = .ptr x.addr ∧ field t.heap x.addr 9 = .ptr y.addr ∧
         field t.heap y.addr 9 = w ∧ sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = n)
      (bank : saved t = pushed u z sites) :
      LocalOutput s u t z l r w (.probe z.closed) sites 0
  | walk {back c τ S T G} {e : EdgeEquality S T G} {y : SiteData}
      (result : Crossing.Result t z y back c l r w)
      (geom : Crossing.Geometry c back τ e)
      (hit : (boundary y back).matches τ back (.equality e))
      (short : y.inner.length < z.inner.length)
      (keep : ∀ i, i ≠ Emit.source 3 → i ≠ arg 7 → saved t i = saved u i)
      (divider : saved t (Emit.source 2) = .nil) :
      LocalOutput s u t z l r w (.walk back) [y] 0
  | reversed {back n f p q} (miss : Walk.target u z back = .nil)
      (data : Walk.NoContact u z back p q l r w n f)
      (heap : t.heap = Walk.tagged f (Walk.fragment z) (saved u (arg 2)) (saved u (arg 3)))
      (bank : saved t = Function.update (saved (Walk.aimed u z back)) (arg 3) (.ptr z.addr))
      (head : (low t).reg 0 = w) :
      LocalOutput s u t z l r w (.walk back) [Walk.fragment z] 0
  | reopen {v : State} {c f n k} {x y : SiteData}
      (head : (low t).reg 0 = .ptr x.addr)
      (heap : t.heap = v.heap) (answer : Answer u v z c f l r n k [x,y])
      (link : field t.heap x.addr 9 = .ptr y.addr) (tail : field t.heap y.addr 9 = w)
      (slices : sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = n)
      (inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted)
      (outer : x.lo = z.lo ∧ y.hi = z.hi) (opened : x.closed = false ∧ y.closed = false)
      (bank : saved t = saved u) :
      LocalOutput s u t z l r w .reopen [x,y] 0
  | terminal {phy pool es xs prior query} {y : SiteData}
      (before : TerminalInput u z phy pool es prior query)
      (emit : xs = Emit.submit (Emit.ticket u query) prior)
      (size : t.size + prior.length = u.size + xs.length)
      (data : y = Archive.suspend z .nil 0 ∅)
      (head : (low t).reg 0 = w) (stream : DisjointCoreBack.LocalSearch.Stream t.heap phy pool es xs)
      (events : saved t (Emit.source 3) = headE xs) (nd : (xs.map Event.slot).Nodup)
      (row : t.heap.lookup y.addr = some (siteRow y (saved u (arg 2)) (saved u (arg 3))))
      (lo : t.heap.lookup y.lo.addr = some (boundRow y.lo))
      (hi : t.heap.lookup y.hi.addr = some (boundRow y.hi))
      (tree : fastSplitter.closed y.handle z.entries (SplitterIO.allBoth _) y.splitterPhi y.storage)
      (link : saved t (arg 3) = .ptr z.addr)
      (keep : ∀ i, i ≠ arg 3 → i ≠ Emit.source 3 → saved t i = saved u i)
      (frame : ∀ i, outsideSite z i → ∀ row, u.heap.lookup i = some row → t.heap.lookup i = some row) :
      LocalOutput s u t z l r w .terminal [y] 0

variable {s u t : State} {z : SiteData} {l r w : Word} {act : Action}
    {sites : List SiteData} {spent : ℕ}

theorem LocalOutput.fixed (out : LocalOutput s u t z l r w act sites spent)
    (i : Fin R_core) (a : i ≠ arg 3) (e : i ≠ Emit.source 3) (k : i ≠ arg 7) : saved t i = saved u i := by
  cases out with
  | ray _ _ _ _ _ _ _ _ keep => exact congrFun keep i
  | walk _ _ _ _ keep => exact keep i e k
  | reversed _ _ _ bank =>
    rw [bank,Function.update_of_ne a,Walk.aimed_keep _ _ _ _ k]
  | reopen _ _ _ _ _ _ _ _ _ keep => exact congrFun keep i
  | terminal _ _ _ _ _ _ _ _ _ _ _ _ _ keep => exact keep i a e
  | probe _ _ _ keep =>
    rw [keep,pushed]
    split
    · exact Function.update_of_ne a ..
    rfl

end DCH.Unified.Merger.DisjointCoreTwoPhase
