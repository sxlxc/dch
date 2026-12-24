module
public import DCH.Unified.Merger.SpineBack.PinFinal
public import DCH.Unified.Merger.DisjointCoreBack.Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
variable {w : Window}

abbrev R_refresh := (16+16) + ((16+16+16+(16+16)) + (35+35))
def refreshSpineRoutine : Routine R_refresh 10 :=
  Banks.join Wipe.both (Banks.join firstCode pinBoth (Fin.castAdd 35 20)) 8
def Window.args (w : Window) := Banks.store
  (Wipe.inputs w.dirty w.limit) (Banks.store w.firstArgs w.pinInputs ∅).reg ∅ |>.reg
def Window.work (w : Window) := Wipe.cost w.dirty + 1 + (w.firstCost + 1 + w.bothCost)

/-- Only the two local shortcut intervals, clipped paths and the new spine are visited. -/
def Window.visits (w : Window) := (w.cuts false).mid.length + (w.cuts true).mid.length +
  (w.clipped false).length + (w.clipped true).length + w.sites.mid.length

def refreshRate := 400 + (Pin.rate+16)*4

private theorem linearAux (a b v u n z t : ℕ) (le : z ≤ n+2)
    (l r : ℕ) (west : l ≤ v+a) (east : r ≤ u+b) :
    (24*l+1+1+(24*r+1))+1+(
    11+1+(66*z+1)+1+(32*a+1+1+(32*b+1))+1+
      ((t+16)*(v+z)+5+1+((t+16)*(u+z)+5))) + 1 ≤
      (400+(t+16)*4)*(1+(a+b+v+u+n)) := by
  have bill := Nat.mul_le_mul_left (t+16) (show v+z+(u+z) ≤ 4*(1+(a+b+v+u+n)) by omega)
  rw [Nat.mul_add,←Nat.mul_assoc] at bill
  rw [Nat.add_mul 400];omega

theorem Window.linear (w : Window) : w.work + 1 ≤ refreshRate * (1+w.visits) :=
  linearAux _ _ _ _ _ _ _ w.size _ _ (w.length false) (w.length true)

theorem refreshSpine_runs (live : LiveGraph x r base g tab) (logic : Logical x I G u)
    (entry : Incoming x tab w I G r g h) (sp : Split k h f) :
    ∃ t j, refreshSpineRoutine.Runs ⟨w.args,k⟩ t w.work k.keys.card ∧ Split t.heap j f ∧
      SpineOverlay x g j ∧ j.lookup r = some (headerRow x) ∧
      j.keys = h.keys ∧ w.work + 1 ≤ refreshRate * (1+w.visits) := by
  obtain ⟨u,start,p⟩ := Wipe.both_runs entry.paths sp
  have a := entry.normalized
  obtain ⟨y,b,first,part,pub⟩ := publish live logic.bare a p
  have levels_ := ((models logic).and (Compare.uniform x)).and a.pins
  obtain ⟨τ,⟨m,test⟩,_⟩ := levels_.exists
  obtain ⟨t,j,go,out,done_⟩ := bothRun live m test a pub part
  have second := (Banks.runs (Fin.castAdd 35 20) first go).mono le_rfl
    (max_le le_rfl first.output_size)
  refine ⟨_,j,(Banks.runs 8 start second).mono le_rfl (max_le le_rfl start.output_size),out,
    ⟨done_.toMask,m.shape.nonempty,m.shape.streams,done_.links,done_.ends,done_.caches,?_⟩,
    done_.header,(done_.keys.trans a.keys.symm).trans Wipe.keys,w.linear⟩
  filter_upwards [levels_,a.support] with σ facts assigned A ca
  obtain ⟨⟨model,ok⟩,frame⟩ := facts
  obtain rfl := Axis.same_input_before ca.bare model.cert
  obtain ⟨v,z,run,p,res⟩ := bothRun live model ok a pub part
  have eq : t = v := by
    obtain ⟨_,e,l,_⟩ := go.call
    obtain ⟨_,d,r,_⟩ := run.call
    exact e.symm.trans ((congrArg pinBoth.memory (l.unique r).1).trans d)
  subst v
  obtain rfl := DisjointCoreBack.sameCore out p
  exact ⟨_,geometry live logic.bare a model assigned frame res⟩

end DCH.Unified.Merger.SpineBack
