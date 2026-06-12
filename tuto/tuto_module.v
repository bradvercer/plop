(**
 *** Sumary 

     The purpose of this tutorial is to help you better understand what Rocq 
     modules are.
     This tutorial should not be seen as a comprehensive guide to all modules, 
     but rather as an introduction. Some elements will not be covered.
     
     The examples provided are generally straightforward to understand and are 
     based on Peano’s axioms for natural numbers.

 *** Table of content
   - 1. Module
    - 1.1. Create Module
    - 1.2. Module type
      - 1.2.1. use Module Type to create Module
      - 1.2.2. Advenced link with module type and Module
      - 
   - 2. fonctor on a Module
    - 2.1. fonctor
    - 2.2. Advenced fonctor

   - 3. Advanced option for Module
    - 3.1. Notation
    - 3.2. Inline

 *** Prerequisites

    - The user should already have some basic Rocq experience: writing
      definitions, lemmas, proofs...

    - It’s good to have some knowledge of the more advanced aspects of Rocq, 
      although I will briefly recap some of these points.

    - The users need to know how Import works; there is no need to know 
      the advanced features.
 **)

(** ** 1. Module *)

(** Modules in Rocq are not essential; it is perfectly possible to create a 
    proof without using them. However, they do make the proof much easier
    to read.
 **)

(** To create our module, all we need to do is :
    Module "name_of_your_module" .
      (list of axiom, Parametre,...)
    End "name_of_your_module".
 **)

(** For example I will recreate natural number**) 
Module Natural.
  Inductive Na: Set :=
    | zero : Na 
    | suc  : Na->Na.
  (** I want the function suc to be injective **)
  Axiom injectif_suc : forall (n m : Na), suc n = suc m <-> n = m.
End Natural.

(** Modules in Rocq are like files within a proof.
    They are relatively independent of the proof.
    For example, an axiom defined in a module can only be used once the module
    has been imported. What holds true for axioms also holds true for the rest.
 **)

Fail Print Na.
Import Natural.
(** If I want to prove that suc is injective, it’s more than trivial,
    given that it is bottom-injective **)
Lemma natural_is_inj : forall (n  m : Na), suc n = suc m -> n = m.
apply injectif_suc. Qed.

(** You can put whatever you like into a module; in the case of the natural
    numbers, there’s just one axiom and a Inductive.
 **)


(** It is entirely possible to nest one module within another;
    in fact, you can even import or export a module.
 **)
Module four_Natural.
  Module two_Natural.
    Import Natural.
    Definition x := Na.
    Definition y := Na.
  End two_Natural.
  Module Dn1 := two_Natural.
  Module Dn2 := two_Natural.
End four_Natural.

Print four_Natural.Dn1.x.

(** This example works, but it isn’t ideal: the Dn1 and Dn2 modules cannot 
    be edited. We’ll look at how to create an “editable module”
 **)

(** To sum up, in this subsection we have looked at how to create modules, 
   but it will be difficult to modify them.
 **)


(** ** 2. Module Type **)
(** We are going to look at a new concept: Type modules. 
    These will enable us to create a module structure.
    Using this structure, we will create other modules.
 **)

(** *** 2.1. Use Module Type to create Module **)
(** To create our module type, all we need to do is :
    Module Type "name_of_module_type".
      (list of axiom, Parametre,...)
    End "name_of_module_type"
 **)

Module Type Couple_of_natural.
  Import Natural.
  Parameter x : Na.
  Parameter y : Na.
End Couple_of_natural.

(** Normally, at this point you might start to doubt my word regarding 
    the usefulness of Module Type. I’ve just recreated the pair of natural
    numbers that was already created, but this pair can be initialised as
    shown in the example below
 **)
(** you need to use "<:" for creat a link with your Module type.
    He was automatically Import Natural.
 **)
Module couple1 <: Couple_of_natural.
  Definition x := zero.
  Definition y := suc( zero).
End couple1.

Print couple1.x.
Print couple1.y.

(** We have just created a module using Module Type; in subsection 2, 
    we will look at how to use Module Type.**)

(** *** 2.2. Advenced link with module type and Module **)

(** In this subsection, we will look at some advanced concepts in module 
    creation using the Type module **)

(** It’s worth noting that creating a module using a Type module takes a while
    to write; we’ll look at how to create a module from a Type module in just 
    one line.
 **)

(** To create it, simply with a another module:
    Module "name_module" : "name_module_type" with (code...) := "a_module".
    one exemple with couple2.
 **)
Module another.
  Import Natural.
  Definition y := zero.
  Definition x := suc zero.
End another.

Module couple2 : Couple_of_natural with Definition x :=  suc(zero) := another.

(** If I want to create a copy of the existing module using a template,
    you can do this:
 **)

Module copy_couple1 := couple1.

Print copy_couple1.
Print copy_couple1.x.

(** Now let’s suppose that your module needs to use several module types. 
    You can easily place them one after the other, as shown below.
 **)

(** You also need to be careful about the name you give to your parameter**)
Module Type One_natural.
  Import Natural.
  Parameter o : Na.
End One_natural.

Module Three_natural <: One_natural <: Couple_of_natural.
  Definition x := zero.
  Definition y := zero.
  Definition o := zero.
End Three_natural.

(** ** 2. fontor on a Module  **)

(** Here, we will look at how to modify a module; once we know its module type,
    we will be able to create applications that are applicable to any module 
    created using that module type.
 **)

(** *** 2.1. fontor **)

(** Here, we’ll create a module that adds an element (for exemple a Definition)
    to our base module.
    Here’s a quick example to help you understand. 
 **)

Module Type Add_axe  (N : Couple_of_natural).
  Definition z := suc(N.x).
End Add_axe.

(** If I want to use this module on a couple_of_natural, I will write this
 **)

Module T_natural := couple1 <+ Add_axe.
Print T_natural.
Print T_natural.x.
Print T_natural.y.
Print T_natural.z.

(** warning the chose of label is very important
 **)
Module error (N : Couple_of_natural).
  Definition x := N.y.
End error.

Fail Module t := couple1 <+ spe.

(** Warning you can use Add_axe on a module if he not be create with 
    Couple_of_natural But you need to Define X and y.
 **)

Module module_with_x.
  Import Natural.
  Definition x := zero.
  Definition y := zero.
End module_with_x .

Module module_with_x_y := module_with_x <+ Add_axe.

(** The examples above are not strictly speaking functors; normally, 
    a functor takes a module and returns another module of a specific type.
 **)
Module Type Plan (N : Couple_of_natural).
  Parameter range : Na -> Na -> Na.
  Definition rang := range N.x N.y.
End Plan.

(** We have a new functor; it will allow us to create modules or module types
    from any element that has a module type of `Couple_of_natural`.
 **)

Module Type P1 := couple1 <+ Plan.
Module P2 := couple1 <+ Plan.
Module Type P3 := Couple_of_natural <+ Plan.

(** *** 2.2. Advenced fonctor
 **)

(** We are going to look at some advanced aspects of functors, in particular
    how to create a functor that takes several modules type and produces 
    another module type.
 **)

Module Type Foo.
  Import Natural.
  Parameter a : Na.
End Foo.

Module Type FunFoo. 
  Import Natural.
  Parameter f: Na->Na.
End FunFoo.

Module Type FusFoo <: FunFoo <: Foo.
  Parameter a : Na.
  Parameter f : Na -> Na.
  Parameter b : Na.
End FusFoo.

Module BigFoo.
  Import Natural.
  Definition a:= zero.
  Definition f := fun x => suc x.
  Definition b := suc zero.
End BigFoo.

Module IsFunFoo : FunFoo := BigFoo .
Module IsFoo : Foo := BigFoo.
Module IsFusFoo : FusFoo := BigFoo.

(** If FusFoo hadn’t been a “Module Type”, we could have used a sequence of 
    <+ tags to create our module.
 **)

Module MFusFoo (N1 : Foo) (N2 : FunFoo) .
  Definition b := suc N1.a.
End MFusFoo.

Module IsMFusFoo := IsFoo <+IsFunFoo  <+ MFusFoo.

(** For the `Type` module with an argument, this argument is required.
    Taking the `Plan` example, we have 
 **)
Module classic_Plan : Plan(couple1).  
  Fixpoint range (x y : Na) : Na:= match (x,y) with
                               |(zero,zero) => zero
                               |(suc n,suc m)=> range n m
                               |(zero,n)=>n
                               |(n,zero) =>n
                                   end.
  Definition rang := range couple1.x couple1.y.
End classic_Plan.

(** We have seen how to use and create modules and module types; 
    you can now use them to improve the visibility of your evidence.
 **)

(** ** 3. Advanced option for Module *)

(** In this section, you will see a few commands that work well with 
    the modules; these tools are particularly useful for improving visibility.
    In this section, we will also discuss the 'Level' parameter.
    The Level is an integer between 0 and 100 (One extra number 200);
    the lower the value, the higher the priority.

           ----- Priority -----
         Hight <---------------> Low
          0 1 2 ------------ 98 99 100
 **)
(** *** 3.1. Notation **)

(** Notations are used to express a function in a more conventional form;
    for example, in the Nat library, `add x y` corresponds to `x + y`. 
    We also have the concept of associativity.
    
**)

Print Natural.
Module Natural_with_op.
  Import Natural.
  Definition sup (x: Na):Na := suc x.
  Fixpoint add (x y: Na) : Na := 
      match (x ,y) with
      | (zero,m) => m
      | (suc n,m) => suc ( add n m)
      end.
  Fixpoint sous (x y :Na) : Na := 
      match (x,y) with 
      | (zero,m) =>zero
      | (n,zero) =>n
      | (suc n,suc m) => sous n m
      end.
  Notation "x +° y" := (add x y) (at level 20, left associativity).
  Notation "x -° y" := (sous x y) (at level 98, left associativity).
  (* We can also assign a scope to our Notation *)
  #[local] Notation " x ++" :=(sup x).
End Natural_with_op.

Import Natural_with_op.

Check (zero +° (suc zero -° suc zero)).
Compute (zero +° (suc zero -° suc zero)).

(* So this Commande do not work.
   Check (zero ++).*)

(** *** 3.2 Inline **)
(** The `inline` command allows you to set a level for a command or a set 
    of commands. If used on its own on a line, it will set the priority of all
    subsequent commands to that level; if written on the same line as, 
    for example, a notation, it will only change the level of the notation.

    If you’ve already worked with assembly language, 
    we’ll change the corresponding flag in our commands.
 **)
Set Inline Level 30.
Check add zero zero.
Set Inline Level 10.
Notation "x ++ y" := (add x y).
Check add zero zero.

(** We were therefore able to change the nation of add by changing +° to ++. *)
(** You can also prioritise the rating of items within a module when 
    creating it.
    you just need to write:
    Module "Name_of_module" ("ident" : "Module_type" [inline at level 20])
    you can change 20 by your Level.
 **)

Module example_of_write (N1 : Couple_of_natural [inline at level 25]).
End example_of_write.
